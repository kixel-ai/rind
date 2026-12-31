#!/usr/bin/env python3
"""Compute replay markers in the same Lake environment as kernel-replay.

Each marker is an empty file whose name holds the hash of what its replay read,
so checkouts that share a directory keep their results side by side.
"""
import hashlib
import json
import os
import re
from functools import cache
from pathlib import Path
import subprocess
import sys
import time

PARTS = (".olean", ".olean.server", ".olean.private")
# As long as admin/prove keeps an unread translation.
UNUSED_SECONDS = 14 * 24 * 60 * 60
# The hash is optional, since markers once kept it inside. Any other file in a
# directory the caller picked, such as a private key, is not this script's.
MARKER = re.compile(r"(.+)\.(?:replay|total)(?:\.[0-9a-f]{64})?\.key")
CLOSURES = "closures.json"


def toolchain_identity(prefix: Path) -> str:
    """Identify an elan toolchain without baking the runner's home directory."""
    return prefix.name


def write_keys(verdicts: Path, new: Path, modules: Path, hits: Path, mode: str) -> None:
    verdicts.mkdir(parents=True, exist_ok=True)
    new.mkdir(parents=True)
    search = [Path(p) for p in os.environ["LEAN_PATH"].split(os.pathsep)]
    # The executable on PATH can be elan, shared across toolchains.
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
    seed = hashlib.sha256(Path(__file__).with_name("kernel-replay.lean").read_bytes())
    seed.update(json.dumps([toolchain_identity(prefix), mode]).encode())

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
    index, imported = {name: number for number, name in enumerate(names)}, []
    # Match repo_closure's batch size for the Windows command-line limit.
    with hits.open("w", newline="\n") as output:
        for start in range(0, len(names), 256):
            batch = names[start:start + 256]
            closures = subprocess.check_output(
                ["lake", "query", "--json", *(f"+{m}:transImports" for m in batch)],
                text=True,
            ).splitlines()
            for module, line in zip(batch, closures, strict=True):
                key, closure = seed.copy(), {module, *json.loads(line)}
                for name in sorted(closure):
                    key.update(fingerprint(name))
                imported.append(sorted(index[name] for name in closure if name in index))
                marker = f"{module}.{mode}.{key.hexdigest()}.key"
                try:
                    # Looks up the marker and renews it in one step, since
                    # another checkout's publish may evict it at any time.
                    os.utime(verdicts / marker)
                    print(module, file=output)
                except FileNotFoundError:
                    (new / marker).touch()
    # What `checked` reads: the modules replayed with each, itself included.
    (new / CLOSURES).write_text(json.dumps([names, imported]))


def checked(new: Path, passed: Path, hits: Path) -> set[str]:
    """The modules a replay that ended early did check, each with every module
    of the replay it imports: those `passed` names, and the earlier hits."""
    names, imported = json.loads((new / CLOSURES).read_text())
    # A killed replay can leave its last line cut short, as another module's name.
    replayed = set(passed.read_text().rpartition("\n")[0].splitlines()) if passed.is_file() else set()
    earlier = set(hits.read_text().splitlines())
    earlier = {number for number, name in enumerate(names) if name in earlier}
    # A hit whose import missed replays again, so it counts only if it passed.
    sound = {number for number in earlier if earlier.issuperset(imported[number])}
    sound |= {number for number, name in enumerate(names) if name in replayed}
    return {names[number] for number in sound if sound.issuperset(imported[number])}


def publish(verdicts: Path, new: Path, only: set[str] | None = None) -> None:
    """Add each passed marker, or those of the modules `only`, then evict those
    no run has used for 14 days."""
    for marker in new.glob("*.key"):
        if only is None or MARKER.fullmatch(marker.name)[1] in only:
            (verdicts / marker.name).touch()
    oldest = time.time() - UNUSED_SECONDS
    for marker in verdicts.glob("*.key"):
        if not MARKER.fullmatch(marker.name):
            continue
        try:
            if marker.stat().st_mtime < oldest:
                marker.unlink()
        except FileNotFoundError:
            pass  # Another checkout evicted it first.


if __name__ == "__main__":
    if sys.argv[1] == "--publish":
        verdicts, new, *partial = map(Path, sys.argv[2:])
        publish(verdicts, new, checked(new, *partial) if partial else None)
    else:
        write_keys(*map(Path, sys.argv[1:5]), sys.argv[5])
