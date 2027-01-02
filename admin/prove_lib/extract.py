"""Translates `rind/src` to Lean: Charon reads the Rust, and Aeneas writes the
Lean, as `proofs/extract/*.toml` says, which `normalize` then installs."""

from __future__ import annotations

import fcntl
import itertools
import json
import os
import platform
import re
import shutil
import tempfile
import time
import threading
import tomllib
from contextlib import contextmanager
from pathlib import Path

from prove_lib import cache, cargo, host, manifest, normalize
from prove_lib.host import DEVNULL, OUT, ROOT, Failed, capture, run


def translate(families):
    """Translate each of `families`, as `proofs/copies.toml` names them, into
    `proofs/.generated/`.

    At most `RIND_PROVE_TRANSLATIONS` run at once, by default one per GiB of the
    memory budget past the first, up to 12. Aeneas takes most of a translation's
    time, and Charon's builds that share a target directory take turns on
    Cargo's lock, each holding its slot while it waits. A slot runs Charon, then
    Aeneas: the largest of each, both `portable`'s, peaked at 1.05 and 0.70 GiB,
    and twelve slots together at 3.7 GiB. Cache-cold on a 64-core host, all 59
    took 199 seconds twelve at once, mostly Charon's turns, and 252 when
    `portable` and `mcu` started near the end.
    """
    host.remove(cache.WROTE)
    cache.WROTE.touch()
    translations = [translation for translation in manifest.load() if translation.name in families]
    if not translations:
        return
    slots = host.count("RIND_PROVE_TRANSLATIONS", lambda: host.jobs_fitting(1, 1, 12))
    store, checking = cache.Cache(), checking_wrappers()
    toolchain = charon_toolchain()
    # Only a miss needs a Cargo checkout or a dependency seed. Set them up
    # once even when several translations miss together.
    target = None
    setup = threading.Lock()
    inputs = {backend: charon_inputs(toolchain, backend) for backend in {backend_of(t) for t in translations}}
    version = capture(["aeneas", "-version"])
    store.connect()

    def one(translation):
        wrappers = checking.get(translation.manifest, ())
        dest = OUT / f"lean-{translation.stem}"
        options = aeneas_options(translation)
        command = charon_command(translation, wrappers, "@ROOT@")
        backend = backend_of(translation)
        key = host.sha256(json.dumps(["charon", inputs[backend], version, command, rustflags(translation), options],
                                     sort_keys=True))

        def make():
            nonlocal target
            with setup:
                if target is None:
                    target = target_directory(toolchain)
            llbc = OUT / f"{translation.stem}.llbc"
            try:
                charon(translation, target, wrappers)
                if charon_inputs(toolchain, backend) != inputs[backend]:
                    raise Failed(f"Rust inputs changed while translating {translation.name}")
                cache.aeneas(store, llbc, dest, options, version)
                if charon_inputs(toolchain, backend) != inputs[backend]:
                    raise Failed(f"Rust inputs changed while translating {translation.name}")
            finally:
                llbc.unlink(missing_ok=True)

        store.get(key, dest, make)

    order = in_turn(translations)
    errors = host.together(slots, [lambda translation=translation: one(translation) for translation in order])
    if failed := [f"translating {translation.name} failed: {error}" for translation, error in zip(order, errors, strict=True) if error]:
        raise Failed("\nadmin/prove: ".join(failed))
    cache.WROTE.write_text("".join(f"{OUT}/lean-{translation.stem}\n" for translation in translations))
    for translation in manifest.layers(translations):
        normalize.install(translation)


def in_turn(translations):
    """A translation of each manifest in turn, so that several target directories
    are in use at once."""
    lists = [[translation for translation in translations if translation.manifest == name] for name in (*manifest.TARGETS, "shared")]
    return [translation for turn in itertools.zip_longest(*lists) for translation in turn if translation]


def charon_command(translation, checking, root):
    """Only the checkout prefix of the destination varies between worktrees."""
    return ["charon", "cargo", "--preset=aeneas", *translation.charon(checking),
            "--dest-file", f"{root}/rind/../{OUT}/{translation.stem}.llbc",
            "--", "-p", "rind", "--lib", "--target", translation.triple]


def rustflags(translation):
    """Use the manifest's flags or Cargo's first applicable environment setting.
    An empty value still overrides lower-priority settings."""
    if translation.rustflags:
        return {"RUSTFLAGS": translation.rustflags}
    triple = translation.triple.upper().replace("-", "_")
    for name in ("CARGO_ENCODED_RUSTFLAGS", "RUSTFLAGS", f"CARGO_TARGET_{triple}_RUSTFLAGS", "CARGO_BUILD_RUSTFLAGS"):
        if name in os.environ:
            return {name: os.environ[name]}
    return {}


def charon(translation, target, checking):
    """Write `<stem>.llbc`. The path is spelled as it always was, since Charon
    writes it into the file, which the translation's cache key hashes."""
    builds, seeds = target
    name = translation.target_dir or translation.triple
    if not all(re.fullmatch(r"[a-zA-Z0-9_-]+", part) for part in (name, translation.triple)):
        raise Failed(f"invalid Charon target directory or triple for {translation.name}")
    directory, seed = builds / name, seeds / name
    environment = {name: value for name, value in os.environ.items()
                   if name != "RUSTFLAGS" and not (name.startswith("CARGO_") and name.endswith("_RUSTFLAGS"))}
    environment.update(rustflags(translation))
    environment["CARGO_TARGET_DIR"] = str(directory)
    # Cargo already serializes these builds within a checkout. Extend that
    # exclusion through the snapshot, without holding a host lock over Charon.
    with (builds / f".{name}.lock").open("a") as local:
        fcntl.flock(local, fcntl.LOCK_EX)
        if not directory.exists():
            restore_seed(directory, seed, translation.triple)
        started = time.time_ns()
        run(charon_command(translation, checking, ROOT), cwd="rind", env=environment, stdin=DEVNULL)
        check_read(translation, directory, started)
        if not (seed / translation.triple / ".rind-seed-complete").exists():
            publish_seed(directory, seed, translation.triple)


@contextmanager
def seed_lock(seed):
    # Keep sweep from unlinking the lock under a waiter or removing a live
    # snapshot. A sweep may have pruned the parent while Charon ran.
    with (seed.parent.parent / ".sweep.lock").open("a") as guard:
        fcntl.flock(guard, fcntl.LOCK_SH)
        seed.parent.mkdir(exist_ok=True)
        with seed.with_name(f".{seed.name}.lock").open("a") as lock:
            yield lock


def restore_seed(directory, seed, triple):
    """Give Cargo its own writable copy, never hard links to the seed."""
    with seed_lock(seed) as lock:
        fcntl.flock(lock, fcntl.LOCK_SH)
        if seed.is_dir() and (seed / triple / ".rind-seed-complete").exists():
            os.utime(seed)
            with tempfile.TemporaryDirectory(dir=directory.parent) as tmp:
                copy = Path(tmp) / "copy"
                run(["cp", "-a", "--reflink=auto", seed, copy])
                copy.rename(directory)


def publish_seed(directory, seed, triple):
    """Atomically publish a dependency-only snapshot, retaining old triples.
    Charon's pinned Cargo keeps each crate's outputs and fingerprints together
    under debug/build/<crate>. Never transplant rind's artifacts or Cargo locks.
    """
    with seed_lock(seed) as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if (seed / triple / ".rind-seed-complete").exists():
            return
        with tempfile.TemporaryDirectory(dir=seed.parent, prefix=".tmp.") as tmp:
            snapshot = Path(tmp) / "snapshot"
            if seed.is_dir():
                run(["cp", "-a", "--reflink=auto", seed, snapshot])
            else:
                snapshot.mkdir()
            run(["cp", "-a", "--reflink=auto", f"{directory}/.", snapshot])
            for path in sorted(snapshot.rglob("*"), key=lambda path: len(path.parts), reverse=True):
                if (path.name in ("Cargo.lock", ".cargo-lock")
                        or (path.name.startswith(".cargo-") and path.name.endswith("-lock"))
                        or path.name == "rind"
                        or path.name.startswith(("rind-", "librind"))):
                    host.remove(path)
            marker = snapshot / triple
            marker.mkdir(parents=True, exist_ok=True)
            (marker / ".rind-seed-complete").touch()
            os.utime(snapshot)
            old = seed.with_name(f".{seed.name}.old-{os.getpid()}")
            host.remove(old)
            had_old = seed.exists()
            if had_old:
                os.replace(seed, old)
            try:
                os.replace(snapshot, seed)
            except BaseException:
                if had_old:
                    os.replace(old, seed)
                raise
            host.remove(old)


def sweep_seeds(root):
    """Drop seeds unused for 14 days and leftovers from interrupted publishes."""
    cutoff = time.time() - 14 * 86400
    root.mkdir(parents=True, exist_ok=True)
    with (root / ".sweep.lock").open("a") as guard:
        try:
            fcntl.flock(guard, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            return
        for directory in root.iterdir():
            if not directory.is_dir():
                continue
            for seed in directory.iterdir():
                if seed.is_dir() and (seed.name.startswith(".tmp.") or ".old-" in seed.name
                                      or seed.stat().st_mtime < cutoff):
                    host.remove(seed)
                elif seed.name.startswith(".") and seed.name.endswith(".lock"):
                    seed.unlink()
            if not any(directory.iterdir()):
                directory.rmdir()


# The backends of which `rind/build.rs` picks one, each with a directory of its own
# in `rind/src/low`.
BACKENDS = ("x86_64", "aarch64", "portable")


def backend_of(translation):
    """The backend that `rind/build.rs` should pick for a translation."""
    arch = translation.triple.partition("-")[0]
    forced = any("rind_portable" in flags for flags in rustflags(translation).values())
    return "portable" if forced or arch not in BACKENDS else arch


def sources(backend):
    """The files in `rind/src` that a build of `backend` may read: all but those in
    the other backends' directories."""
    others = tuple(f"rind/src/low/{other}/" for other in BACKENDS if other != backend)
    return [path for path in host.files_under(["rind/src"]) if not path.startswith(others)]


def check_read(translation, directory, started):
    """Fail if the build read a file in `rind/src` that the translation's key leaves
    out, by the list the compiler wrote of the files it read. What it reads follows
    from the files in the key, so a later edit to the others can't change that."""
    listed = [path for path in directory.rglob("rind-*.d") if path.stat().st_mtime_ns >= started]
    if not listed:
        raise Failed(f"Charon's build of {translation.name} listed no files it read")
    source, keyed = Path("rind/src").resolve(), {Path(path).resolve() for path in sources(backend_of(translation))}
    for path in listed:
        # As Make spells them, a space in a path escaped. `#[path]` leaves its `..` in.
        words = re.split(r"(?<!\\)\s+", path.read_text())
        read = {Path(word.removesuffix(":").replace("\\ ", " ")).resolve() for word in words if word}
        if source / "lib.rs" not in read:
            raise Failed(f"{path} does not list rind/src/lib.rs")
        if left_out := sorted(file for file in read - keyed if file.is_relative_to(source)):
            raise Failed(f"Charon's build of {translation.name} read {left_out[0]}, which its cache key leaves out")


def charon_inputs(toolchain, backend):
    """Hash the Rust inputs of `backend`'s translations: all of `rind/src` but the
    other backends' directories, which `check_read` holds each build to. Flags and
    resolved manifest arguments enter each translation's key separately."""
    settings = [path for directory in (Path(".cargo"), Path("rind/.cargo"))
                for path in (directory / "config", directory / "config.toml") if path.is_file()]
    env = {name: value for name, value in os.environ.items()
           if name.startswith(("CHARON_", "CARGO_PROFILE_", "CARGO_UNSTABLE_"))
           or name in ("RUSTC_BOOTSTRAP", "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER")}
    files = host.files_hash(["Cargo.toml", "rind/Cargo.toml", "rind/build.rs", *sources(backend), *settings])
    # lib.rs includes this through a symlink, which files_hash skips.
    readme = host.sha256(Path("rind/README.md").read_bytes())
    return host.sha256(json.dumps([toolchain, platform.system(), platform.machine(), env, files, readme, lock_inputs()],
                                  sort_keys=True))


def lock_inputs():
    """As bytes.rind_lock, kept separate because importing bytes would put
    the HOL Light jobs in the Lean verdict's module closure."""
    manifest, lock = (tomllib.loads(Path(name).read_text()) for name in ("rind/Cargo.toml", "Cargo.lock"))
    left = [spec.get("package", name) if isinstance(spec, dict) else name
            for table in (manifest, *manifest.get("target", {}).values())
            for kind in ("dependencies", "build-dependencies") for name, spec in table.get(kind, {}).items()]
    seen = []
    while left:
        want = left.pop().split()
        found = [package for package in lock["package"] if [package["name"], package["version"]][:len(want)] == want[:2]]
        if not found:
            raise Failed(f"Cargo.lock has no {want}")
        for package in found:
            if not package.get("checksum"):
                raise Failed(f"Cargo.lock has no checksum for {package['name']}, whose sources are not hashed")
            if package not in seen:
                seen.append(package)
                left += package.get("dependencies", [])
    return "\n".join(sorted(json.dumps(package, sort_keys=True) for package in seen))


def aeneas_options(translation):
    options = ["-backend", "lean", "-split-files", "-abort-on-error"]
    if translation.aeneas_defaults:
        options += ["-no-progress-bar"]
    else:
        options += ["-filter-trait-methods", "-no-progress-bar", "-max-recdepth", str(translation.recdepth)]
    return [*options, "-subdir", translation.subdir, "-namespace", translation.namespace]


def checking_wrappers():
    """For each target, the checking wrappers `admin/parse-asm` emits."""
    wrappers = {target: [] for target in manifest.CHECKED}
    for row in capture(["python3", "admin/prove-bytes", "list"]).splitlines():
        arch, kind, path, *_ = row.split()
        if kind == "block" and path.endswith("_unchecked") and arch in wrappers:
            wrappers[arch].append("crate::" + path.removeprefix("rind::").removesuffix("_unchecked"))
    if not all(wrappers.values()):
        raise Failed("found no checking wrappers in rind/src/low")
    return wrappers


def charon_toolchain():
    charon_path = shutil.which("charon")
    if not charon_path:
        raise Failed("cannot run charon: it is not on PATH", 127)
    version = capture(["rustc", "-vV"])
    return f"{Path(charon_path).resolve(strict=True)}\n{version}\n"


def target_directory(toolchain):
    """Where Charon's builds go, in a directory for each triple or backend. Cargo
    can reuse a build script's output across builds whose cfgs differ, such as
    `just ci`'s portable cross builds, leaving `rind_backend` naming another
    backend than the one compiled, and Cargo's lock is per directory, so builds
    of different targets run at once.

    It is keyed by the toolchain Charon builds with, since Cargo reuses a build
    across a bump that keeps the compiler's version string, such as nixpkgs's,
    and fails with "can't find crate for `cfg_if`". Charon is a wrapper naming its
    nightly Rust and standard library sysroots by store path, so its resolved
    path, with the compiler's `-vV` for a Charon outside Nix, changes with any of
    them.
    """
    return prepare_target(host.sha256(toolchain)[:16])


def prepare_target(key):
    """Keep each live build in its checkout. Only cold copies expire here,
    since another invocation can still be using a different toolchain."""
    builds = cargo.link_target(Path.cwd(), local=True) / f"prove-{key}"
    builds.mkdir(parents=True, exist_ok=True)
    root = host.CACHE / "charon-seed"
    seeds = root / f"{key}-{host.sha256(Path('Cargo.lock').read_bytes())}"
    sweep_seeds(root)
    seeds.mkdir(exist_ok=True)
    return builds, seeds
