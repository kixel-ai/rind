"""Recover stock Lake artifacts in proofs/ and standalone verified-garbage,
and run the isolated proof build under admin/prove's checkout lock.

See "Lake restores empty artifacts" in UPSTREAM.md.
"""

import hashlib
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
# The workspace that reads the proof build, which `proofs` writes.
REPLAY = Path(".lake/replay.toml")


def environment(workspace, proofs=False):
    """The variables that `lake env` sets in `workspace`, or None where Lake
    fails, whose own run then says why. Lake loads every dependency's
    configuration to answer, so callers ask once for many runs of Lean."""
    dump = [sys.executable, "-c", "import json, os; print(json.dumps(dict(os.environ)))"]
    result = subprocess.run(["lake", *(["-f", REPLAY] if proofs else []), "env", *dump], cwd=workspace,
                            stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
    return None if result.returncode else json.loads(result.stdout)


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


def empty_outputs(lib):
    for path in lib.rglob("*"):
        if path.name.endswith((*STOCK_PARTS, ".ilean")) and not path.stat().st_size:
            yield path


def unlink_empty():
    modules = set()
    cache = None
    for package, lib in libraries():
        for path in empty_outputs(lib):
            stem = path.name.split(".", 1)[0]
            module = path.with_name(stem)
            modules.add("+" + ".".join(module.relative_to(lib).parts))
            path.unlink()
            # Read Lake's own mapping even if the shared object has since been
            # replaced. Never search (or modify) a cache other writers are filling.
            print(f"admin/prove: empty {path}", file=sys.stderr)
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
    return sorted(modules)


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
    # As for the replay verdicts, retire versions unused for two weeks.
    oldest = time.time() - 14 * 86400
    for old in stock.parent.glob("vjeux--slean---*"):
        if old in (cache, stock) or old.is_symlink() or not re.fullmatch(r"vjeux--slean---v[0-9.]+-slean\.[0-9.]+", old.name):
            continue
        try:
            if old.is_dir() and old.stat().st_mtime < oldest:
                shutil.rmtree(old)
        except FileNotFoundError:
            pass  # Another checkout evicted it.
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


def toolchain(binary):
    """A copy of slean's toolchain in the checkout, which takes the modules in
    its library directory for Lean's own. Its programs are copies, since a
    program finds that directory from where its own file is."""
    source, copy = binary.parent.resolve(), SLEAN / "toolchain"
    origin, lib = copy / "origin", copy / "lib/lean"
    if not (origin.is_symlink() and origin.readlink() == source):
        # First, so that an interrupted removal leaves no copy that looks whole.
        origin.unlink(missing_ok=True)
        if copy.exists():
            shutil.rmtree(copy)
        lib.mkdir(parents=True)
        for path in source.iterdir():
            if path.name == "bin":
                shutil.copytree(path, copy / "bin", symlinks=True)
                (copy / "bin").chmod(0o755)
            elif path.name != "lib":
                (copy / path.name).symlink_to(path)
        for path in (source / "lib").iterdir():
            if path.name != "lean":
                (copy / "lib" / path.name).symlink_to(path)
        for path in (source / "lib/lean").iterdir():
            (lib / path.name).symlink_to(path)
        origin.symlink_to(source)
    for path in lib.iterdir():  # Another scope's packages.
        if path.is_dir() and not path.is_symlink():
            shutil.rmtree(path)
        elif path.readlink().parent != source / "lib/lean":
            path.unlink()
    return (copy / "bin").absolute(), lib


def pinned():
    """The library directories of the packages that the manifest pins to a
    commit, and a digest of those pins. One whose checkout is edited, or at
    another commit, is not pinned."""
    import git_env  # Only a proof build needs it.

    git_env.clear()
    manifest = json.loads(Path("lake-manifest.json").read_text())
    names, pins = set(), []
    for package in manifest["packages"]:
        name = package["name"].strip("«»")
        if package["type"] != "git":
            continue
        pins.append([name, package["url"], package["rev"], package["subDir"] or ""])
        git = ["git", "-C", Path(manifest["packagesDir"]) / name]
        found = [subprocess.run([*git, *args], capture_output=True, text=True)
                 for args in (["rev-parse", "HEAD"], ["status", "--porcelain", "--untracked-files=no"])]
        if not any(run.returncode for run in found) and [run.stdout.strip() for run in found] == [package["rev"], ""]:
            names.add(name)
        else:
            pins[-1].append("edited")
    return [path for name, path in libraries() if name in names], hashlib.sha256(json.dumps(sorted(pins)).encode()).hexdigest()


def proof_config(config, targets, pins):
    """Preserve the libraries' Lean options but give slean explicit globs.
    A stock checker import must have no slean target, even transitively."""
    header = 'name = "rind"\nenableArtifactCache = true\nrestoreAllArtifacts = true\n'
    # Every module's trace holds the arguments. Lean ignores a `weak` option it
    # does not know.
    header += f'moreLeanArgs = ["-Dweak.rind.packages={pins}"]\n'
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


def proofs(modules):
    """Stock and slean elaborate disjoint sets. Replay reads both."""
    binary = slean()
    split = modules.index("--")
    dependencies, targets = modules[:split], modules[split + 1:]
    if any(not m.startswith("Rind.") for m in targets):
        sys.exit("only Rind proof modules may be built by slean")
    config = Path("lakefile.toml").read_text()
    if targets:
        # For each import, slean's Lake hashes every installed file it reaches,
        # 8 GB with Mathlib, into the importer's trace, and keeps none of it for
        # the next import. It takes those beside Lean's own library as part of
        # the toolchain, so the packages at pinned commits go there, with the
        # pins in every trace instead. Only the modules that change stay here.
        # Replay reads stock's files, whatever slean read.
        stock = SLEAN / "stock"
        if stock.exists():
            shutil.rmtree(stock)
        stock.mkdir(parents=True)
        (stock / "lakefile.toml").write_text('name = "stock"\n')
        outside, pins = pinned()
        # slean tells its library's modules by the first part of their names, so
        # a name that both hold keeps all of its modules here, and so does one of
        # Lean's own, whose directory the copy only links.
        fixed = {m for m in dependencies if any((lib / f"{m.replace('.', '/')}.olean").is_file() for lib in outside)}
        mixed = {"Init", "Lake", "Lean", "Std", *(path.name for path in (binary.parent / "lib/lean").iterdir())}
        mixed |= {m.split(".", 1)[0] for m in (*dependencies, *targets) if m not in fixed}
        fixed = [m for m in sorted(fixed) if m.split(".", 1)[0] not in mixed]
        binary, lib = toolchain(binary)
        if not link_modules(fixed, outside, lib, STOCK_PARTS) or not link_modules(
                sorted(set(dependencies) - set(fixed)), [path for _, path in libraries()], stock / LIB, STOCK_PARTS):
            return 1
        (SLEAN / "lakefile.toml").write_text(proof_config(config, targets, pins))
        for name in ("Rind", ".generated"):
            link = SLEAN / name
            link.unlink(missing_ok=True)
            link.symlink_to(Path("../..") / name)
        env = dict(os.environ, SLEAN_PACK="0", SLEAN_CDN="0", LAKE_CACHE_DIR=str(proof_cache(binary)))
        # One slean process elaborates every module and shares the environments
        # they load, so a thread costs it far less than a stock `lean` process.
        env["RIND_PROVE_BUILD_THREADS"] = env.get("RIND_PROVE_SLEAN_THREADS") or str(fitting(env, *SLEAN_THREADS))
        result = lake(["build", *(f"+{m}" for m in targets)], env, binary=binary / "lake", cwd=SLEAN)
        if result.returncode:
            return result.returncode

    # Neither toolchain's stale outputs from a different scope are visible.
    replay = Path(".lake/replay/lib/lean")
    if replay.exists():
        shutil.rmtree(replay)
    replay.mkdir(parents=True)
    root = [m for m in dependencies if m.startswith(("Rind.", "Foundations."))]
    if not link_modules(root, [LIB], replay, STOCK_PARTS) or not link_modules(targets, [SLEAN / LIB], replay):
        return 1
    REPLAY.write_text('buildDir = ".lake/replay"\n' + config)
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
    if args[0] == "proof-cache":
        # For CI to restore the shared mappings of slean's own scope into.
        print(proof_cache(slean()))
        return 0
    # The caller runs this in `environment`'s variables already, so the first
    # attempt needs no Lake. A retry has another cache, and asks Lake again.
    direct = args[1:] if args[0].startswith("in-") else None
    args = [args[0].removeprefix("in-"), *args[1:]]
    if args[0] == "proof-env":
        args = ["-f", str(REPLAY), "env", *args[1:]]
    # Lean's stdout can be JSON or an inventory. Discard the failed attempt's
    # partial output on recovery and keep rebuild progress off that stream.
    build = args[0] == "build"

    def attempt(env, stdout=None):
        if args[0] == "proofs":
            return proofs(args[1:])
        if direct and env is os.environ:
            return subprocess.run(direct, env=env, stdout=stdout).returncode
        return lake(args, env, stdout=stdout).returncode

    with tempfile.TemporaryFile() as output:
        status = attempt(os.environ, stdout=None if build else output)
        if status and (modules := unlink_empty()):
            print("admin/prove: retrying once with an isolated Lake cache", file=sys.stderr)
            with tempfile.TemporaryDirectory(dir=".lake") as directory:
                env = dict(os.environ, LAKE_CACHE_DIR=str(Path(directory).resolve()))
                if not build:
                    rebuild = lake(["build", *modules], env, stdout=sys.stderr)
                    if rebuild.returncode:
                        return rebuild.returncode
                return attempt(env)
        if not build:
            output.seek(0)
            shutil.copyfileobj(output, sys.stdout.buffer)
        return status


if __name__ == "__main__":
    sys.exit(run(sys.argv[1:]))
