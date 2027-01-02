"""Recover stock Lake artifacts in proofs/ and standalone verified-garbage,
and run the isolated proof build under admin/prove's checkout lock.

See "Lake restores empty artifacts" in UPSTREAM.md.
"""

import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time
import tomllib

LIB = Path(".lake/build/lib/lean")
OLEANS = (".olean", ".olean.server", ".olean.private")
STOCK_PARTS = (*OLEANS, ".ir", ".ir.sig")


def libraries(workspace=Path(".")):
    manifest = json.loads((workspace / "lake-manifest.json").read_text(encoding="utf-8"))
    # Lake quotes «verified-garbage» in manifests, but its cache records
    # use the unquoted name even when VG is the root of the build.
    yield manifest["name"].strip("«»"), workspace / LIB
    for package in manifest["packages"]:
        name = package["name"].strip("«»")
        if package["type"] == "path":
            root = Path(package["dir"])
        else:
            root = Path(manifest["packagesDir"]) / name / (package["subDir"] or "")
        tree = workspace / root / LIB
        # Never unlink through a dependency pointing outside this checkout.
        if tree.resolve().is_relative_to(workspace.resolve()):
            yield name, tree


def local_cache(workspace, cache):
    """Start the run with private cache entries only. Even after migration,
    a plain Lake invocation could have imported old service mappings and
    left build traces which Lake promotes to a fresh cache."""
    toolchain = (workspace / "lean-toolchain").read_text().strip().replace("/", "--").replace(":", "---")
    builds = [lib.parents[1] for _, lib in build_libraries(workspace)]
    builds += [workspace / "spec/.lake/build", workspace / ".lake/replay"]
    for build in builds:
        if build.exists():
            if not build.resolve().is_relative_to(workspace.resolve()):
                sys.exit(f"admin/prove: build outside checkout: {build}")
            shutil.rmtree(build)
    directory = cache / "lake-local" / toolchain
    directory.mkdir(parents=True, exist_ok=True)
    os.utime(directory)
    return directory


def empty_outputs(lib):
    for path in lib.rglob("*"):
        if path.name.endswith((*STOCK_PARTS, ".ilean")) and not path.stat().st_size:
            yield path


def build_libraries(workspace=Path(".")):
    yield from libraries(workspace)
    yield None, workspace / SLEAN / LIB


def unlink_empty(command):
    stock, proofs = set(), set()
    cache = None
    trees = build_libraries() if command in ("proofs", "proof-env") else libraries()
    for package, lib in trees:
        for path in empty_outputs(lib):
            stem = path.name.split(".", 1)[0]
            module = path.with_name(stem)
            relative = module.relative_to(lib)
            if not package and command == "proof-env" and not (Path(".lake/replay/lib/lean") / relative).with_suffix(".olean").is_symlink():
                # An empty output outside the projected set can belong to a
                # renamed or deleted source. Only proofs rebuilds the view.
                path.unlink()
                continue
            modules = stock if package else proofs
            modules.add("+" + ".".join(relative.parts))
            path.unlink()
            # Read Lake's own mapping even if the shared object has since been
            # replaced. Never search (or modify) a cache other writers are filling.
            print(f"admin/prove: empty {path}", file=sys.stderr)
            if not package:
                continue  # slean has its own cache and mapping format.
            trace = module.with_suffix(".trace")
            try:
                data = json.loads(trace.read_text(encoding="utf-8"))
                if cache is None:
                    cache = Path(subprocess.check_output(["lake", "env", "printenv", "LAKE_CACHE_DIR"], text=True).strip())
                outputs = data["outputs"]
                parts = [*outputs["o"], outputs["i"], outputs.get("r"), outputs.get("rs")]
                name = next(item for item in parts if isinstance(item, str) and item.endswith(path.name[len(stem):]))
                record = cache / "outputs" / package / (data["depHash"] + ".json")
                print(f"admin/prove: {cache / 'artifacts' / name} from {record}", file=sys.stderr)
            except (OSError, ValueError, KeyError, TypeError, StopIteration, subprocess.CalledProcessError) as error:
                print(f"admin/prove: cannot identify cache entry from {trace}: {error}", file=sys.stderr)
    return sorted(stock), sorted(proofs)


# See "slean refuses external modules with Lake traces" in UPSTREAM.md.
# slean's workspace contains exactly the two proof libraries. Dependencies
# appear as installed files without sources, targets or Lake traces. slean
# ignores the parent's LEAN_PATH while building, and rejects an external
# module with a trace as a stale product of its own workspace.
SLEAN = Path(".lake/slean")
# The GiB `fitting` allows each of slean's build threads, and the most of them.
SLEAN_THREADS = (1.5, 8)


def slean():
    if not os.environ.get("RIND_SLEAN_BIN"):
        sys.exit("admin/prove: no RIND_SLEAN_BIN, run in the flake's prove shell")
    return Path(os.environ["RIND_SLEAN_BIN"])


SLEAN_RELEASE = re.compile(r"vjeux--slean---v[0-9.]+-slean\.[0-9.]+\Z")
SLEAN_DAYS = 14


def active_slean_caches(parents, now):
    """Discover real release directories and retire versions no build uses."""
    found = {}
    for parent in sorted(parents):
        for path in sorted(parent.glob("vjeux--slean---*")):
            if not SLEAN_RELEASE.fullmatch(path.name) or path.is_symlink() or not path.is_dir():
                continue
            if path.name in found:
                sys.exit(f"{found[path.name]} and {path} are both the cache of one slean version")
            try:
                if path.stat().st_mtime_ns < now - SLEAN_DAYS * 86400 * 10**9:
                    shutil.rmtree(path)
                    print(f"{path.name}: deleted, unused for {SLEAN_DAYS} days", file=sys.stderr)
                    continue
            except FileNotFoundError:
                continue  # Another checkout evicted it.
            found[path.name] = path
    return found


def proof_cache(binary):
    tag = json.loads((binary.parent / "slean-release.json").read_text())["tag"]
    # elan's cache can be a symlink into /scratch/lake-cache.
    stock = subprocess.check_output(["lake", "env", "printenv", "LAKE_CACHE_DIR"], text=True).strip()
    stock = Path(stock).resolve()
    cache = stock.parent / f"vjeux--slean---{tag}"
    if cache.resolve() == stock:
        sys.exit("slean and stock Lean need separate LAKE_CACHE_DIRs")
    cache.mkdir(parents=True, exist_ok=True)
    os.utime(cache)
    active_slean_caches({stock.parent}, time.time_ns())
    return cache


def link_modules(modules, libraries, dest, parts=OLEANS):
    """Project only these compiled modules, never traces or the whole build.
    Even a stray Mathlib/ in slean's output cannot enter stock replay."""
    for module in modules:
        relative = module.replace(".", "/")
        source = next((lib for lib in libraries if (lib / f"{relative}.olean").is_file()), None)
        if not source:
            sys.exit(f"missing Lean module: {module}")
        target = dest / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        for suffix in parts:
            part = source / (relative + suffix)
            if part.is_file():
                if not part.stat().st_size:
                    print(f"admin/prove: empty {part}", file=sys.stderr)
                    return False
                target.with_suffix(suffix).symlink_to(part.absolute())
    return True


def proof_config(config, targets):
    """Preserve the libraries' Lean options but give slean explicit globs.
    A stock checker import must have no slean target, even transitively."""
    header = 'name = "rind"\nenableArtifactCache = true\nrestoreAllArtifacts = true\n'
    header += '[[require]]\nname = "stock"\npath = "stock"\n'
    generated = {glob for lib in tomllib.loads(config)["lean_lib"] if lib["name"] == "RindGenerated"
                 for glob in lib["globs"]}
    for section in re.split(r"(?m)^(?=\[\[)", config):
        if not section.startswith("[[lean_lib]]"):
            continue
        lib = tomllib.loads(section)["lean_lib"][0]
        if lib["name"] not in ("Rind", "RindGenerated"):
            continue
        names = [m for m in targets if (m in generated) == (lib["name"] == "RindGenerated")]
        if names:
            body = re.sub(r"(?ms)^globs = \[.*?\]", "", section)
            header += body + "globs = " + json.dumps(names) + "\n"
    return header


def build_proofs(targets, env, cache):
    env = dict(env, SLEAN_PACK="0", SLEAN_CDN="0", LAKE_CACHE_DIR=str(cache))
    # One slean process shares the imported environments across all threads.
    env["RIND_PROVE_BUILD_THREADS"] = env.get("RIND_PROVE_SLEAN_THREADS") or str(fitting(env, *SLEAN_THREADS))
    return lake(["build", *targets], env, stdout=sys.stderr, binary=slean() / "lake", cwd=SLEAN).returncode


def proofs(modules, env, isolated):
    """Stock and slean elaborate disjoint sets. Replay reads both."""
    split = modules.index("--")
    dependencies, targets = modules[:split], modules[split + 1:]
    if any(not m.startswith("Rind.") for m in targets):
        sys.exit("only Rind proof modules may be built by slean")
    config = Path("lakefile.toml").read_text()
    if targets:
        cache = Path(env["LAKE_CACHE_DIR"]) / "slean" if isolated else proof_cache(slean())
        # Lake hashes these installed files, including transitive imports,
        # into the importing modules' traces.
        stock = SLEAN / "stock"
        if stock.exists():
            shutil.rmtree(stock)
        stock.mkdir(parents=True)
        (stock / "lakefile.toml").write_text('name = "stock"\n')
        if not link_modules(dependencies, [path for _, path in libraries()], stock / LIB, STOCK_PARTS):
            return 1
        (SLEAN / "lakefile.toml").write_text(proof_config(config, targets))
        for name in ("Rind", ".generated"):
            link = SLEAN / name
            link.unlink(missing_ok=True)
            link.symlink_to(Path("../..") / name)
        if status := build_proofs([f"+{m}" for m in targets], env, cache):
            return status

    # Neither toolchain's stale outputs from a different scope are visible.
    replay = Path(".lake/replay/lib/lean")
    if replay.exists():
        shutil.rmtree(replay)
    replay.mkdir(parents=True)
    root = [m for m in dependencies if m.startswith(("Rind.", "Foundations."))]
    if not link_modules(root, [LIB], replay, STOCK_PARTS) or not link_modules(targets, [SLEAN / LIB], replay):
        return 1
    Path(".lake/replay.toml").write_text('buildDir = ".lake/replay"\n' + config)
    return 0


def fitting(env, each, most):
    """Build threads that fit in the live memory at `each` GiB beside 6, up to
    `most`. See admin/prove_lib/lake.py's measurements."""
    budget = Path(__file__).with_name("memory-budget")
    live = int(subprocess.check_output([sys.executable, budget, "--live"])) >> 30
    gib = min(live, int(env.get("RIND_PROVE_MAX_MEMORY_GIB") or 32))
    return max(1, min(most, int(subprocess.check_output(["nproc"])), int((gib - 6) / each)))


def lake(args, env, stdout=None, *, binary="lake", cwd=None):
    if args[0] != "build":
        return subprocess.run(["lake", *args], env=env, stdout=stdout)
    # Sample at build time, including after a failed Lean check.
    threads = env.get("RIND_PROVE_BUILD_THREADS") or env.get("LEAN_NUM_THREADS")
    # Standalone VG has no Mathlib. Keep Lake's own default
    # there, including on recovery, unless the caller sets a budget (ArmPilot).
    if not threads and Path.cwd().name == "verified-garbage":
        return subprocess.run(["lake", *args], env=env, stdout=stdout)
    if not threads:
        threads = str(fitting(env, 3, 4))
    return subprocess.run([binary, *args], cwd=cwd, env=dict(env, LEAN_NUM_THREADS=threads), stdout=stdout)


def run(args):
    command = args[0]
    if args[0] == "proof-env":
        args = ["-f", ".lake/replay.toml", "env", *args[1:]]
    # Lean's stdout can be JSON or an inventory. Discard the failed attempt's
    # partial output on recovery and keep rebuild progress off that stream.
    build = args[0] == "build"

    def attempt(env, stdout=None, isolated=False):
        if args[0] == "proofs":
            return proofs(args[1:], env, isolated)
        return lake(args, env, stdout=stdout).returncode

    with tempfile.TemporaryFile() as output:
        status = attempt(os.environ, stdout=None if build else output)
        if status:
            stock, targets = unlink_empty(command)
        if status and (stock or targets):
            print("admin/prove: retrying once with an isolated Lake cache", file=sys.stderr)
            with tempfile.TemporaryDirectory(dir=".lake") as directory:
                env = dict(os.environ, LAKE_CACHE_DIR=str(Path(directory).resolve()))
                if stock and not build:
                    rebuild = lake(["build", *stock], env, stdout=sys.stderr)
                    if rebuild.returncode:
                        output.seek(0)
                        shutil.copyfileobj(output, sys.stderr.buffer)
                        return rebuild.returncode
                if targets and args[0] != "proofs":
                    if failed := build_proofs(targets, env, Path(directory).resolve() / "slean"):
                        output.seek(0)
                        shutil.copyfileobj(output, sys.stderr.buffer)
                        return failed
                return attempt(env, isolated=True)
        if not build:
            output.seek(0)
            shutil.copyfileobj(output, sys.stdout.buffer)
        return status


if __name__ == "__main__":
    sys.exit(run(sys.argv[1:]))
