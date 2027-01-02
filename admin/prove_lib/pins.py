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
# A source that may read what no key covers is checked every time. This sees the
# module's own text only, not what a command it imports reads.
READS = re.compile(rb"\bIO\b|\bFS\b|\bFilePath\b|\binclude_(?:str|bytes)\b")


@cache
def digest(path, _state):
    with open(path, "rb") as stream:
        return hashlib.file_digest(stream, "sha256").digest()


def state(path, edits=False):
    """What changes when the file `path` does, or None if there is none. With
    `edits`, also when it is written and restored; a new hard link counts too."""
    try:
        found = os.stat(path)
    except FileNotFoundError:
        return None
    return found.st_ino, found.st_size, found.st_mtime_ns, found.st_ctime_ns if edits else 0


def file_digest(path):
    """The hash of the file `path`, read again once it changes."""
    return digest(str(path), state(path))


class Passed:
    """The markers of one run of the check `kind`, which `seed` describes.

    `loads` gives the compiled modules that the check of each module loads, and
    `env` is the one it runs in. `sources` gives the source it reads, if any."""

    def __init__(self, directory, env, kind, seed, loads, sources=None):
        self.directory, self.env, self.kind, self.seed = Path(directory), env, kind, seed
        self.loads, self.sources = loads, sources or {}
        # Taken before the text is read, so a later edit always shows.
        self.edits = self.source_states(loads)
        self.markers = self.name(loads)

    def source_states(self, modules):
        return {module: state(self.sources[module], edits=True) for module in modules if module in self.sources}

    def name(self, modules):
        """The marker of each of `modules` over the files as they are now, but
        none for one that no marker may stand for."""
        search = [Path(path) for path in self.env["LEAN_PATH"].split(os.pathsep) if path]
        # The toolchain's name, as elan gives it, not the home directory it is in.
        start = hashlib.sha256(json.dumps([Path(self.env["LEAN_SYSROOT"]).name, self.seed]).encode())

        @cache
        def compiled(module):
            """The hash of the module's build, or None where a part is missing or
            empty, which Lean then reports or `lean_cache` restores."""
            relative = module.replace(".", "/")
            base = next((path / relative for path in search if (path / f"{relative}.olean").is_file()), None)
            if base is None:
                return None
            found = hashlib.sha256(module.encode())
            for suffix in PARTS:
                part = Path(f"{base}{suffix}")
                if now := state(part):
                    if not now[1]:
                        return None
                    found.update(suffix.encode() + digest(str(part), now))
            return found.digest()

        markers = {}
        for module in modules:
            key = start.copy()
            if module in self.sources:
                text = Path(self.sources[module]).read_bytes()
                if READS.search(text):
                    continue
                key.update(hashlib.sha256(text).digest())
            builds = [compiled(name) for name in sorted(self.loads[module])]
            if None not in builds:
                key.update(b"".join(builds))
                markers[module] = self.directory / f"{module}.{self.kind}.{key.hexdigest()}.key"
        return markers

    def has(self, module):
        """Whether `module` passed before, renewing its marker in the same step,
        since another checkout may evict it at any time."""
        try:
            os.utime(self.markers[module])
            return True
        except (KeyError, FileNotFoundError):
            return False

    def save(self, modules):
        """Record that `modules` passed, apart from any whose files changed since
        the keys were made: the check may have read another version."""
        now = self.name(modules)
        states = self.source_states(modules)
        self.directory.mkdir(parents=True, exist_ok=True)
        for module in modules:
            marker = self.markers.get(module)
            if marker and marker == now.get(module) and states.get(module) == self.edits.get(module):
                marker.touch()


def evict(directory):
    """Delete the markers that no run has used for two weeks."""
    oldest = time.time() - UNUSED_SECONDS
    for marker in Path(directory).glob("*.key"):
        try:
            if MARKER.fullmatch(marker.name) and marker.stat().st_mtime < oldest:
                marker.unlink()
        except FileNotFoundError:
            pass  # Another checkout evicted it first.
