#!/usr/bin/env python3
"""Compute replay markers in the same Lake environment as kernel-replay."""
import hashlib
import json
import os
from functools import cache
from pathlib import Path
import subprocess
import sys
import tempfile

PARTS = (".olean", ".olean.server", ".olean.private")


def write_keys(verdicts: Path, new: Path, modules: Path, hits: Path, mode: str) -> None:
    verdicts.mkdir(parents=True, exist_ok=True)
    new.mkdir(parents=True)
    search = [Path(p) for p in os.environ["LEAN_PATH"].split(os.pathsep)]
    # The executable on PATH can be elan, shared across toolchains.
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
    seed = hashlib.sha256(Path(__file__).with_name("kernel-replay.lean").read_bytes())
    seed.update(json.dumps([str(prefix.resolve()), mode]).encode())

    @cache
    def fingerprint(name):
        relative = name.replace(".", "/")
        for directory in search:
            base = directory / relative
            if Path(f"{base}.olean").is_file():
                break
        else:
            raise RuntimeError(f"kernel-replay-cache: missing {name}.olean")
        digest = hashlib.sha256(name.encode())
        for suffix in PARTS:
            part = Path(f"{base}{suffix}")
            if part.is_file():
                with part.open("rb") as stream:
                    digest.update(suffix.encode())
                    digest.update(hashlib.file_digest(stream, "sha256").digest())
        return digest.digest()

    names = modules.read_text().splitlines()
    # Match repo_closure's batch size for the Windows command-line limit.
    with hits.open("w", newline="\n") as output:
        for start in range(0, len(names), 256):
            batch = names[start:start + 256]
            closures = subprocess.check_output(
                ["lake", "query", "--json", *(f"+{m}:transImports" for m in batch)],
                text=True,
            ).splitlines()
            for module, line in zip(batch, closures, strict=True):
                key = seed.copy()
                for name in sorted({module, *json.loads(line)}):
                    key.update(fingerprint(name))
                marker = f"{module}.{mode}.key"
                value = key.hexdigest() + "\n"
                old = verdicts / marker
                if old.is_file() and old.read_text() == value:
                    print(module, file=output)
                else:
                    (new / marker).write_text(value, newline="\n")


def publish(verdicts: Path, new: Path) -> None:
    """Replace each passed marker atomically, even across filesystems."""
    with tempfile.TemporaryDirectory(dir=verdicts) as stage:
        for marker in new.glob("*.key"):
            temp = Path(stage) / marker.name
            temp.write_bytes(marker.read_bytes())
            os.replace(temp, verdicts / marker.name)


if __name__ == "__main__":
    if sys.argv[1] == "--publish":
        publish(Path(sys.argv[2]), Path(sys.argv[3]))
    else:
        write_keys(*map(Path, sys.argv[1:5]), sys.argv[5])
