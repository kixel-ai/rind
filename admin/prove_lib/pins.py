"""Which stock rechecks (see `lake.PIN_CHECK`) passed before, over the same bytes.

`slean` runs these elaborators too, but only stock Lean's answer counts, and its
answer depends only on the source, the command, the toolchain and the compiled
modules the source imports. A marker is an empty file in the run's verdict
directory whose name hashes all of those. A run without a verdict directory, as
`--no-verdict-cache` asks for, neither reads nor writes one.
"""

import hashlib
import json
import os
import re
import time
from functools import cache
from pathlib import Path

PARTS = (".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig")
MARKER = re.compile(r".+\.pin\.[0-9a-f]{64}\.key")
# As long as admin/kernel-replay-cache.py keeps its markers.
UNUSED_SECONDS = 14 * 24 * 60 * 60
# A source that may read what no key covers is rechecked every time.
READS = re.compile(rb"\bIO\.(?:FS|Process|getEnv)\b|\binclude_(?:str|bytes)\b")


class Passed:
    """The markers of one run's rechecks. `closures` gives each module's
    transitive imports, and `env` is the one the recheck runs in."""

    def __init__(self, directory, env, command, sources, closures):
        self.directory = Path(directory)
        search = [Path(path) for path in env["LEAN_PATH"].split(os.pathsep) if path]
        # The toolchain's name, as elan gives it, not the home directory it is in.
        seed = json.dumps([Path(env["LEAN_SYSROOT"]).name, command]).encode()
        self.markers = {}

        @cache
        def compiled(module):
            relative = module.replace(".", "/")
            base = next((path / relative for path in search if (path / f"{relative}.olean").is_file()), None)
            if base is None:
                raise FileNotFoundError(f"{module}.olean")
            digest = hashlib.sha256(module.encode())
            for suffix in PARTS:
                part = Path(f"{base}{suffix}")
                if part.is_file():
                    with part.open("rb") as stream:
                        digest.update(suffix.encode() + hashlib.file_digest(stream, "sha256").digest())
            return digest.digest()

        for module, source in sources.items():
            text = Path(source).read_bytes()
            if READS.search(text):
                continue
            key = hashlib.sha256(seed)
            key.update(hashlib.sha256(text).digest())
            for name in sorted(set(closures[module]) - {module}):
                key.update(compiled(name))
            self.markers[module] = self.directory / f"{module}.pin.{key.hexdigest()}.key"

    def has(self, module):
        """Whether `module` passed before, renewing its marker in the same step,
        since another checkout may evict it at any time."""
        try:
            os.utime(self.markers[module])
            return True
        except (KeyError, FileNotFoundError):
            return False

    def add(self, module):
        """Record that stock Lean accepted `module`."""
        if module in self.markers:
            self.directory.mkdir(parents=True, exist_ok=True)
            self.markers[module].touch()


def evict(directory):
    """Delete the markers that no run has used for two weeks."""
    oldest = time.time() - UNUSED_SECONDS
    for marker in Path(directory).glob("*.pin.*.key"):
        try:
            if MARKER.fullmatch(marker.name) and marker.stat().st_mtime < oldest:
                marker.unlink()
        except FileNotFoundError:
            pass  # Another checkout evicted it first.
