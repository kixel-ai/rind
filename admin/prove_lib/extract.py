"""Translates `rind/src` to Lean: Charon reads the Rust, and Aeneas writes the
Lean, as `proofs/extract/*.toml` says, which `normalize` then installs."""

from __future__ import annotations

import itertools
import os
import re
import shutil
from pathlib import Path

from prove_lib import cache, host, manifest, normalize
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
    translations = [translation for translation in manifest.load() if translation.family in families]
    if not translations:
        return
    slots = host.count("RIND_PROVE_TRANSLATIONS", lambda: host.jobs_fitting(1, 1, 12))
    store, target, checking = cache.Cache(), target_directory(), checking_wrappers()
    store.connect()

    def one(translation):
        charon(translation, target, checking.get(translation.manifest, ()))
        cache.aeneas(store, OUT / f"{translation.stem}.llbc", OUT / f"lean-{translation.stem}", aeneas_options(translation))

    order = in_turn(translations)
    errors = host.together(slots, [lambda translation=translation: one(translation) for translation in order])
    if failed := [f"translating {translation.name} failed: {error}" for translation, error in zip(order, errors, strict=True) if error]:
        raise Failed("\nadmin/prove: ".join(failed))
    for translation in manifest.layers(translations):
        normalize.install(translation)


def in_turn(translations):
    """A translation of each manifest in turn, so that several target directories
    are in use at once."""
    lists = [[translation for translation in translations if translation.manifest == name] for name in (*manifest.TARGETS, "shared")]
    return [translation for turn in itertools.zip_longest(*lists) for translation in turn if translation]


def charon(translation, target, checking):
    """Write `<stem>.llbc`. The path is spelled as it always was, since Charon
    writes it into the file, which the translation's cache key hashes."""
    environment = dict(os.environ, CARGO_TARGET_DIR=str(target / (translation.target_dir or translation.triple)))
    if translation.rustflags:
        environment["RUSTFLAGS"] = translation.rustflags
    run(["charon", "cargo", "--preset=aeneas", *translation.charon(checking),
         "--dest-file", f"{ROOT}/rind/../{OUT}/{translation.stem}.llbc",
         "--", "-p", "rind", "--lib", "--target", translation.triple], cwd="rind", env=environment, stdin=DEVNULL)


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


def target_directory():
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
    charon_path = shutil.which("charon")
    if not charon_path:
        raise Failed("cannot run charon: it is not on PATH", 127)
    version = capture(["rustc", "-vV"])
    key = host.sha256(f"{Path(charon_path).resolve(strict=True)}\n{version}\n")[:16]
    prepare_target(key)
    return ROOT / "target" / f"prove-{key}"


def prepare_target(key):
    """Remove the build directories of other toolchains, so they do not grow.
    First let mbx restore an evicted target, before Charon overrides
    CARGO_TARGET_DIR. Only direct, toolchain-keyed directories are removed."""
    target = Path("target")
    if target.is_symlink() and not target.exists():
        environment = {name: value for name, value in os.environ.items() if name != "CARGO_TARGET_DIR"}
        run(["mbx", "check", "-q", "-p", "rind", "--lib"], env=environment)
    target.mkdir(exist_ok=True)
    for directory in target.iterdir():
        match = re.fullmatch(r"prove-([0-9a-f]{16})(-portable|-mcu)?", directory.name)
        if match and match[1] != key and directory.is_dir() and not directory.is_symlink():
            host.remove(directory)
