"""Retry a failed proofs/ Lake build or Lean check under admin/prove's checkout lock.

See "Lake restores empty artifacts" in UPSTREAM.md.
"""

import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def unlink_empty():
    lib = Path(".lake/build/lib/lean")
    modules = set()
    cache = None
    for path in lib.rglob("*"):
        if not path.name.endswith((".olean", ".olean.private", ".olean.server", ".ilean")) or path.stat().st_size:
            continue
        stem = path.name.split(".", 1)[0]
        module = path.with_name(stem)
        modules.add("+" + ".".join(module.relative_to(lib).parts))
        # Read Lake's own mapping even if the shared object has since been
        # replaced. Never search (or modify) a cache other writers are filling.
        print(f"admin/prove: empty {path}", file=sys.stderr)
        trace = module.with_suffix(".trace")
        if trace.exists():
            data = json.loads(trace.read_text())
            if cache is None:
                cache = Path(subprocess.check_output(["lake", "env", "printenv", "LAKE_CACHE_DIR"], text=True).strip())
            outputs = data["outputs"]
            name = next(item for item in [*outputs["o"], outputs["i"]] if item.endswith(path.name[len(stem):]))
            record = cache / "outputs/rind" / (data["depHash"] + ".json")
            print(f"admin/prove: {cache / 'artifacts' / name} from {record}", file=sys.stderr)
        path.unlink()
    return sorted(modules)


def run(args):
    # Lean's stdout can be JSON or an inventory. Discard the failed attempt's
    # partial output on recovery and keep rebuild progress off that stream.
    build = args[0] == "build"
    with tempfile.TemporaryFile() as output:
        result = subprocess.run(["lake", *args], stdout=None if build else output)
        if result.returncode and (modules := unlink_empty()):
            print("admin/prove: retrying once with an isolated Lake cache", file=sys.stderr)
            with tempfile.TemporaryDirectory(dir=".lake") as directory:
                env = dict(os.environ, LAKE_CACHE_DIR=str(Path(directory).resolve()))
                if not build:
                    rebuild = subprocess.run(["lake", "build", *modules], env=env, stdout=sys.stderr)
                    if rebuild.returncode:
                        return rebuild.returncode
                return subprocess.run(["lake", *args], env=env).returncode
        if not build:
            output.seek(0)
            shutil.copyfileobj(output, sys.stdout.buffer)
        return result.returncode


if __name__ == "__main__":
    sys.exit(run(sys.argv[1:]))
