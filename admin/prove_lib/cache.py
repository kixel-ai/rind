"""The cache `admin/prove` keeps its translations in, which hosts share.

Translations take most of a run's time, and an edit to the proofs alone changes
none. Each entry holds what one translation wrote, under a key that hashes
everything it reads, so checkouts and hosts share it. Entries unread for 14 days
go. A miss here reads the artifact cache, an S3-style store whose base URL
`ARTIFACT_CACHE_URL` or else `${XDG_CONFIG_HOME:-$HOME/.config}/artifact-cache/url`
holds, at `rind/translations/<key>.tar.gz`. With the writers' token in `token`
beside that file, a new entry goes there too, so one translation serves every
host. The store expires and evicts its own objects. A run that names no store
shares nothing; with one, an unreachable store fails the run. Without the token,
or where `ARTIFACT_CACHE_URL` names the store, the run only reads it.
"""

from __future__ import annotations

import fcntl
import os
import re
import shlex
import threading
import time
from pathlib import Path

from prove_lib import host
from prove_lib.host import OUT, Failed, capture, run, say, status_of

# Plain HTTP only to this host, as through a forwarder, since an upload carries
# the token and a download is unauthenticated.
ALLOWED = re.compile(r"https://|http://(localhost|127(\.[0-9]+){3}|\[::1\])(:[0-9]+)?(/|$)")


class Cache:
    def __init__(self):
        self.store = self.token = ""
        self.curl = ["curl"]
        self.open(host.CACHE / "translations")

    def open(self, directory):
        self.directory = directory
        directory.mkdir(parents=True, exist_ok=True)
        for path in directory.iterdir():
            # A sweep in another run may take one first.
            try:
                if path.is_file() and time.time() - path.stat().st_mtime > 15 * 86400:
                    path.unlink(missing_ok=True)
            except FileNotFoundError:
                pass

    def connect(self):
        """Read the artifact cache's URL and token, on every run, so a host's change
        takes effect without a restart.

        A run whose environment names the store reads it without a token, and
        keeps what it reads apart from this host's own translations, so a run that
        names none, such as the weekly full check on the same runner, still
        translates from source.
        """
        directory = Path(os.environ.get("XDG_CONFIG_HOME") or Path.home() / ".config") / "artifact-cache"
        url, token = directory / "url", directory / "token"
        if named := os.environ.get("ARTIFACT_CACHE_URL"):
            source, self.store = "ARTIFACT_CACHE_URL", named
            self.open(host.CACHE / "translations-read-only")
        elif url.exists():
            source, self.store = url, url.read_text().strip("\n")
        else:
            say(f"no ARTIFACT_CACHE_URL or {url}, so translations stay on this host")
            return
        self.store = self.store.removesuffix("/")
        if not ALLOWED.match(self.store):
            raise Failed(f"{source} holds neither an https URL nor an http one on this host")
        if not self.store.startswith("https://"):
            # Nor through a proxy, which would carry it off this host.
            self.curl = ["curl", "--noproxy", "*"]
        if not named and token.is_file():
            self.token = token.read_text().strip("\n")
        if not self.token:
            say(f"reading translations from {self.store} without writing to it")

    def entry(self, key):
        return self.directory / f"{key}.tar.gz"

    def get(self, key, dest, make):
        """Fill `dest`, which this empties first, with what `make` writes there, or
        take what an earlier run under `key` wrote there from the cache.

        Each lookup holds `<key>.lock`, so of the runs on this host that miss one
        key at once, one translates and the rest wait, then unpack its entry;
        other keys run alongside. No command inherits the lock, so a translator
        that outlives a killed run cannot hold it. Opening the lock truncates it,
        which renews its mtime against the 14-day sweep; a sweep that unlinks one
        as a run opens it costs only a duplicate translation, since publication is
        a rename.
        """
        lock = host.open_lock(self.directory / f"{key}.lock", inherited=False)
        try:
            fcntl.flock(lock, fcntl.LOCK_EX)
            self.fill(key, dest, make)
        finally:
            os.close(lock)

    def fill(self, key, dest, make):
        entry = self.entry(key)
        partial = Path(f"{entry}.{os.getpid()}")
        host.fresh(dest)
        archive = entry if entry.is_file() else partial if self.download(key, partial) else None
        if archive:
            if status_of(["tar", "-xzf", archive, "-C", dest]) == 0:
                if archive == partial:
                    partial.rename(entry)
                else:
                    os.utime(entry)
                return
            say(f"rebuilding translation {key} after a failed unpack")
            archive.unlink()
            host.fresh(dest)
        make()
        try:
            run(["tar", "-czf", partial, "-C", dest, "."])
            partial.rename(entry)
        finally:
            partial.unlink(missing_ok=True)
        if self.token:
            self.upload(key, entry, partial)

    def object(self, key):
        return f"{self.store}/rind/translations/{key}.tar.gz"

    def request(self, *args, **options):
        """The HTTP status of a request, or nothing where curl fails.

        curl retries what it holds transient, such as a 503, after a wait that
        doubles from one second, or the store's `Retry-After` if longer. An outage
        that outlasts the retries still fails the run.
        """
        try:
            return capture([*self.curl, "-sS", "--retry", "5", "--retry-max-time", "60", "-w", "%{http_code}", *args], **options)
        except Failed:
            return ""

    def download(self, key, dest):
        """Whether the store has the entry, which this then writes to `dest`."""
        if not self.store:
            return False
        # The store refuses objects over 1 GiB, so a longer body is not one.
        code = self.request("--max-filesize", "1G", "-o", dest, self.object(key))
        if code != "200":
            dest.unlink(missing_ok=True)
            if code != "404":
                raise Failed(f"cannot read {self.object(key)}{code and f', HTTP {code}'}")
        return code == "200"

    def upload(self, key, entry, reply):
        # A file, not a pipe, since the store wants a Content-Length; the header
        # through standard input keeps the token out of `ps`. A 3xx passes
        # `curl -f` without storing anything, so only a 2xx does. The reply goes to
        # a file because curl truncates its output before a retry, which fails on
        # /dev/null once a refusal has had a body.
        code = self.request("-o", reply, "-T", entry, "-H", "@-", self.object(key), input=f"Authorization: Bearer {self.token}\n")
        reply.unlink(missing_ok=True)
        if not re.fullmatch(r"2..", code):
            raise Failed(f"cannot write {self.object(key)}{code and f', HTTP {code}'}")


# The directories this run's translations wrote, one to a line. A stand-in for
# Rust that Aeneas leaves out needs no signature where a template in one of them
# declares its type (`declare_templates` in admin/lean_dependencies.py), so this
# records only directories Aeneas actually wrote.
WROTE = OUT / "aeneas-wrote"
recording = threading.Lock()


def aeneas(cache, llbc, dest, options, command="aeneas"):
    """Run Aeneas on the `.llbc` file `llbc` into `dest`, through the cache.

    The key is the `.llbc`, hashed as `rooted_hash` hashes it, since Charon writes
    the destination's path into it; Aeneas's version; and the options. Charon
    lists one of its maps in another order on macOS than on Linux, so the two
    share no entries. Charon itself runs every time: it costs little once its
    target directory is warm, and the key would otherwise have to name every file
    the crate's build reads.

    Each translation runs in one domain. Aeneas's default pool of OCaml domains
    writes the same Lean for some 15 times the CPU, so four at once contend: on a
    64-core host all of them took 637 seconds, and 259 in one domain each. Alone,
    the pool is faster on a third of them, by at most 12 seconds.
    """
    options = ["-sequential", *options]
    digest = host.rooted_hash([llbc]).split()[0]
    key = host.sha256("\n".join([capture([command, "-version"]), *map(shlex.quote, options), digest, ""]))
    cache.get(key, dest, lambda: run([command, *options, "-dest", dest, llbc]))
    with recording, open(WROTE, "a") as file:
        print(dest, file=file)
