"""Checks of compiled modules that passed before, over the same bytes.

Two checks keep markers: the stock rechecks of `lake.PIN_CHECK`, and the
`bv_decide` certificates that `admin/check-bv-lrat` hands to cake_lpr. What each
says depends only on its own code and arguments, the toolchain, the modules it
loads and, for a recheck, the source. A marker is an empty file in the run's
verdict directory whose name hashes all of those. A run without a verdict
directory, as `--no-verdict-cache` asks for, neither reads nor writes one.
"""

import hashlib
import json
import os
import re
import time
from functools import cache
from pathlib import Path

PARTS = (".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig")
MARKER = re.compile(r".+\.(?:pin|lrat)\.[0-9a-f]{64}\.key")
# As long as admin/kernel-replay-cache.py keeps its markers.
UNUSED_SECONDS = 14 * 24 * 60 * 60
# A source that may read what no key covers is rechecked every time.
READS = re.compile(rb"\bIO\.(?:FS|Process|getEnv)\b|\binclude_(?:str|bytes)\b")


@cache
def digest(path, _modified, _size, _inode):
    """The hash of the file `path`, read again once it changes."""
    with open(path, "rb") as stream:
        return hashlib.file_digest(stream, "sha256").digest()


def file_digest(path):
    found = os.stat(path)
    return digest(str(path), found.st_mtime_ns, found.st_size, found.st_ino)


class Passed:
    """The markers of one run of the check `kind`, which `seed` describes.

    `loads` gives the compiled modules that the check of each module loads, and
    `env` is the one it runs in. `sources` gives the source it reads, if any."""

    def __init__(self, directory, env, kind, seed, loads, sources=None):
        self.directory, self.markers = Path(directory), {}
        search = [Path(path) for path in env["LEAN_PATH"].split(os.pathsep) if path]
        # The toolchain's name, as elan gives it, not the home directory it is in.
        start = hashlib.sha256(json.dumps([Path(env["LEAN_SYSROOT"]).name, seed]).encode())

        @cache
        def compiled(module):
            relative = module.replace(".", "/")
            base = next((path / relative for path in search if (path / f"{relative}.olean").is_file()), None)
            if base is None:
                raise FileNotFoundError(f"{module}.olean")
            found = hashlib.sha256(module.encode())
            for suffix in PARTS:
                part = Path(f"{base}{suffix}")
                if part.is_file():
                    found.update(suffix.encode() + file_digest(part))
            return found.digest()

        for module, names in loads.items():
            key = start.copy()
            if sources:
                text = Path(sources[module]).read_bytes()
                if READS.search(text):
                    continue
                key.update(hashlib.sha256(text).digest())
            for name in sorted(names):
                key.update(compiled(name))
            self.markers[module] = self.directory / f"{module}.{kind}.{key.hexdigest()}.key"

    def has(self, module):
        """Whether `module` passed before, renewing its marker in the same step,
        since another checkout may evict it at any time."""
        try:
            os.utime(self.markers[module])
            return True
        except (KeyError, FileNotFoundError):
            return False

    def add(self, module):
        """Record that `module` passed."""
        if module in self.markers:
            self.directory.mkdir(parents=True, exist_ok=True)
            self.markers[module].touch()


def evict(directory):
    """Delete the markers that no run has used for two weeks."""
    oldest = time.time() - UNUSED_SECONDS
    for marker in Path(directory).glob("*.key"):
        try:
            if MARKER.fullmatch(marker.name) and marker.stat().st_mtime < oldest:
                marker.unlink()
        except FileNotFoundError:
            pass  # Another checkout evicted it first.
