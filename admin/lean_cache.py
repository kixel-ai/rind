"""Recover empty Lake artifacts in proofs/ and standalone verified-garbage.

See "Lake restores empty artifacts" in UPSTREAM.md.
"""

import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def libraries(workspace=Path(".")):
    manifest = json.loads((workspace / "lake-manifest.json").read_text(encoding="utf-8"))
    lib = Path(".lake/build/lib/lean")
    # Lake quotes «verified-garbage» in manifests, but its cache records
    # use the unquoted name even when VG is the root of the build.
    yield manifest["name"].strip("«»"), workspace / lib
    for package in manifest["packages"]:
        name = package["name"].strip("«»")
        if package["type"] == "path":
            root = Path(package["dir"])
        else:
            root = Path(manifest["packagesDir"]) / name / (package["subDir"] or "")
        tree = workspace / root / lib
        # Never unlink through a dependency pointing outside this checkout.
        if tree.resolve().is_relative_to(workspace.resolve()):
            yield name, tree


def empty_outputs(lib):
    for path in lib.rglob("*"):
        if path.name.endswith((".olean", ".olean.private", ".olean.server", ".ilean")) and not path.stat().st_size:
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
                name = next(item for item in [*outputs["o"], outputs["i"]] if isinstance(item, str) and item.endswith(path.name[len(stem):]))
                record = cache / "outputs" / package / (data["depHash"] + ".json")
                print(f"admin/prove: {cache / 'artifacts' / name} from {record}", file=sys.stderr)
            except (OSError, ValueError, KeyError, TypeError, StopIteration, subprocess.CalledProcessError) as error:
                print(f"admin/prove: cannot identify cache entry from {trace}: {error}", file=sys.stderr)
    return sorted(modules)


def lake(args, env, stdout=None):
    if args[0] != "build":
        return subprocess.run(["lake", *args], env=env, stdout=stdout)
    # Sample at build time, including after a failed Lean check.
    threads = env.get("RIND_PROVE_BUILD_THREADS") or env.get("LEAN_NUM_THREADS")
    # Standalone VG has no Mathlib or MlDsaRoutines. Keep Lake's own default
    # there, including on recovery, unless the caller sets a budget (ArmPilot).
    if not threads and Path.cwd().name == "verified-garbage":
        return subprocess.run(["lake", *args], env=env, stdout=stdout)
    if not threads:
        budget = Path(__file__).with_name("memory-budget")
        live = int(subprocess.check_output([sys.executable, budget, "--live"])) >> 30
        gib = min(live, int(env.get("RIND_PROVE_MAX_MEMORY_GIB") or 32))
        # See admin/prove's Lake measurements: 15 GiB for one, then 4 GiB each.
        threads = str(max(1, min(4, int(subprocess.check_output(["nproc"])), (gib - 11) // 4)))
    return subprocess.run(["lake", *args], env=dict(env, LEAN_NUM_THREADS=threads), stdout=stdout)


def run(args):
    # Lean's stdout can be JSON or an inventory. Discard the failed attempt's
    # partial output on recovery and keep rebuild progress off that stream.
    build = args[0] == "build"
    with tempfile.TemporaryFile() as output:
        result = lake(args, os.environ, stdout=None if build else output)
        if result.returncode and (modules := unlink_empty()):
            print("admin/prove: retrying once with an isolated Lake cache", file=sys.stderr)
            with tempfile.TemporaryDirectory(dir=".lake") as directory:
                env = dict(os.environ, LAKE_CACHE_DIR=str(Path(directory).resolve()))
                if not build:
                    rebuild = lake(["build", *modules], env, stdout=sys.stderr)
                    if rebuild.returncode:
                        return rebuild.returncode
                return lake(args, env).returncode
        if not build:
            output.seek(0)
            shutil.copyfileobj(output, sys.stdout.buffer)
        return result.returncode


if __name__ == "__main__":
    sys.exit(run(sys.argv[1:]))
