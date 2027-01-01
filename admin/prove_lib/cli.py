"""The command line of `admin/prove`, which checks rind's proofs.

An argument checks only those proofs; with none, a run checks the bytes, the HOL
Light proofs, the Lean proofs and the specs they trust.

`bytes` checks that rind's build of imported assembly matches the instructions
covered by its proof, declares each register they let it change, and that rind's
Apple build holds the same bytes as its Linux build for each proven routine,
whatever its layout, or its row says `os = "linux"`, which `admin/apple-bytes`
describes, that the axioms `admin/hol-axioms` generates from HOL Light theorems'
statements are the committed ones, and that the vendored Vale, SAW, and NSym
excerpts are their upstream Git objects' lines. With `--routine`, it compares only
that routine's code and the axioms about it. That and `--cached`, which checks
everything, fail rather than spend tens of minutes printing statements that no
earlier run cached. `quotes`, which `lean` and a run
of everything include, checks those excerpts offline.

`hol-light <arch>` checks only that target's HOL Light proofs of assembly rind
runs, against the object code rind's build emits: rind's own, the upstream ones a
✓ in `benchmarks/verified/` rests on, named `upstream_<proof>`, and the
routine proofs rind's fork of s2n-bignum changes. Given proofs, it checks only
those and the proofs that load them. `--fast` skips each proof that passed under
its current key before. `session` checks nothing: it starts a HOL Light session
for developing the proofs of a target.

`cosim`, which no other run includes since it needs an x86_64 CPU with AVX2,
checks the instructions rind adds to s2n-bignum's x86 model against this CPU. `vg`, which no other run includes either,
checks pyca/verified-garbage's code for this CPU's target against VG's Lean models.

`lean` translates rind's Rust and checks the Lean proofs. Given modules, it builds
only those and what they import, translating the families
`admin/lean-translations` selects from their imports, and skips the Rust quotation
checks, the intrinsic vectors and the release code but for `lean RindIsa.Rust`,
which checks that code alone. `--replay` also replays those modules, and
`--changed` checks what a diff can change. A whole or `--changed` run that is due
checks this host cannot run, such as Kraken's on anything but x86_64 Linux, names
them and exits 2 before it translates or builds anything. `--allow-partial` runs
the rest there, on Linux or aarch64 macOS. The other checks run on Linux. Only the
replay finds some `bv_decide` certificates, so a `--changed` run on macOS, which
cannot check those, may exit 69 after it instead.

A `lean` run exits 1 where a proof or check fails, 69 where all it ran passed but
some check due could not run on this host, and 65 where every proof passed but
`benchmarks/lean-proofs` or a mark no longer matches them. 75 and 124 mean that
no Lean slot came free or the time budget ran out.

`spec-tests` tests the Lean specs the proofs trust on a fixed sample, or on every
vector under `SPEC_TESTS_FULL=1`, with `SPEC_TESTS_SERVER` running a binary that
`spec-server` linked before. After editing a spec, link it again or unset that.
`model-check` tests the executable models of Rust with the same driver.

`drop-listings` rewrites the release build's drop code in `proofs/Rind/Drop/` and
the certificates whose paths changed; with `--check`, it only fails if they are
stale, which takes no Lean, so `just ci` runs it.

`key` checks nothing either: it prints the key that check's result is cached
under, which `keys.py` describes, running only what the key hashes. After
`key lean`, `lean --reuse-key` checks what that run translated and built instead
of repeating it.

Run it in a dev shell: `just prove` enters `prove`, `sh/subshell.sh hol-light --
admin/prove hol-light` the one for HOL Light, the cosimulation, the bytes alone,
their keys, or a session, and `sh/subshell.sh vg -- admin/prove vg` the one for
VG, which also suffices for `lean ArmPilot`. A run keeps Aeneas's translations for
the next in `~/.cache/rind/`, as `cache.py` describes; the Lean proofs' Lake
outputs stay in Lake's own cache.
"""

from __future__ import annotations

import importlib
import os
import re
import sys
from dataclasses import dataclass, field
from pathlib import Path

from prove_lib import host
from prove_lib.host import OUT, ROOT, Failed, capture

ARCHES = ("x86_64", "aarch64")
USAGE = """usage: admin/prove [--verdict-dir <dir> | --no-verdict-cache] [--fast] \
[bytes [--cached | --routine <name>] | hol-light [<x86_64 | aarch64> [<proof>...]] | cosim | vg [--update-inventory] | \
lean [--allow-partial] [--changed[=<base>] | --reuse-key | --replay <module>... | <module>...] | quotes | spec-tests | spec-server | model-check | \
drop-listings [--check | --self-test] | session <x86_64 | aarch64> [<file>] | \
key <hol-light <x86_64 | aarch64> | cosim | bytes | lean>]"""

# The module that runs each check, by name, since a key that hashed this file's
# imports would hash every check's.
MODULES = {
    "bytes": "bytes", "hol-light": "hol_light", "cosim": "cosim", "vg": "vg", "lean": "lean", "quotes": "quotes",
    "spec-tests": "spec", "spec-server": "spec", "model-check": "spec", "drop-listings": "drop_listings", "session": "session",
}


@dataclass
class Options:
    # The check to run, or nothing for all.
    only: str = ""
    # Whether to print the check's key instead.
    key_only: bool = False
    verdict_dir: str = ""
    fast: bool = False
    # `bytes`: the one routine to check, or whether a full check fails rather
    # than print HOL Light statements that are not cached.
    routine: str = ""
    cached: bool = False
    # `hol-light` and `session`: the target, and the proofs or file.
    arch: str = ""
    proofs: list[str] = field(default_factory=list)
    file: str = ""
    # `lean`: the modules to build, the base of the diff to check, and whether to
    # replay the modules or to reuse what `key lean` translated.
    modules: list[str] = field(default_factory=list)
    changed: str = ""
    replay: bool = False
    reuse: bool = False
    # And whether to run what this host can where it cannot run every check due.
    allow_partial: bool = False
    update_inventory: bool = False
    drop_check: str = ""
    # `spec-tests`: a binary linked elsewhere.
    spec_server: str = ""
    # Where a key goes: the caller's stdout, once `main` moves this run's to stderr.
    key_file: object = None

    def print_key(self, key):
        print(key, file=self.key_file or sys.stdout, flush=True)


def usage():
    return Failed(USAGE, 2)


def parse(args):
    """The options `args` give, with the caller's paths resolved."""
    options, args = Options(), list(args)
    caches = True
    if args[:1] == ["--no-verdict-cache"]:
        caches = False
        args.pop(0)
    elif args and args[0].split("=")[0] == "--verdict-dir":
        first = args.pop(0)
        options.verdict_dir = first.partition("=")[2] if "=" in first else args.pop(0) if args else ""
        if not options.verdict_dir:
            raise usage()
    named = not caches or options.verdict_dir
    if args[:1] == ["--fast"]:
        options.fast = True
        args.pop(0)
    if args[:1] == ["key"]:
        options.key_only = True
        args.pop(0)
        if not (len(args) == 2 and args[0] == "hol-light" and args[1] or len(args) == 1 and args[0] in ("cosim", "bytes", "lean")):
            raise usage()
    if args:
        options.only = args.pop(0)
        if options.only not in MODULES:
            raise usage()
    READERS.get(options.only, read_none)(options, args)
    if options.fast and (options.only != "hol-light" or options.key_only):
        raise Failed("--fast applies only to hol-light", 2)
    if named and (options.key_only or options.only not in ("", "lean", "vg")):
        raise Failed("verdict cache options require lean, vg or a run of everything", 2)
    # Only the workflow can opt CI into its main-only actions/cache restore.
    if not named and os.environ.get("GITHUB_ACTIONS") != "true" and not options.key_only:
        options.verdict_dir = str(host.CACHE / "verdicts")
    if options.verdict_dir:
        options.verdict_dir = str(ROOT / options.verdict_dir)
    if server := os.environ.get("SPEC_TESTS_SERVER"):
        # Only `spec-tests` takes one, so a full run always tests the specs it builds.
        if options.only != "spec-tests":
            raise Failed("only spec-tests takes SPEC_TESTS_SERVER", 2)
        options.spec_server = existing(server)
        if not os.path.isfile(options.spec_server) or not os.access(options.spec_server, os.X_OK):
            raise Failed(f"SPEC_TESTS_SERVER, {options.spec_server}, must be an executable file")
    return options


def existing(path):
    """The caller's `path`, which must exist, wherever this run goes."""
    try:
        return str(Path(path).resolve(strict=True))
    except OSError as error:
        raise Failed(f"{path}: {error.strerror}") from None


def read_none(options, args):
    if args:
        raise usage()


def read_bytes(options, args):
    if args == ["--cached"]:
        options.cached = True
    elif args:
        if len(args) != 2 or args[0] != "--routine" or not args[1]:
            raise usage()
        options.routine = args[1]


def read_vg(options, args):
    if args not in ([], ["--update-inventory"]):
        raise usage()
    options.update_inventory = bool(args)


def read_drop_listings(options, args):
    if args not in ([], ["--check"], ["--self-test"]):
        raise usage()
    options.drop_check = "".join(args)


def read_hol_light(options, args):
    options.arch, options.proofs = args[0] if args else "", args[1:]
    if args and options.arch not in ARCHES:
        raise usage()
    for proof in options.proofs:
        if not re.fullmatch(r"[A-Za-z0-9_]+", proof):
            raise Failed(f"{proof} is not a proof's name, such as ct_compare_16", 2)


def read_session(options, args):
    if len(args) not in (1, 2) or args[0] not in ARCHES:
        raise usage()
    options.arch = args[0]
    options.file = existing(args[1]) if len(args) == 2 else ""


def read_lean(options, args):
    if "--allow-partial" in args:
        options.allow_partial = True
        args.remove("--allow-partial")
    if args[:1] == ["--replay"]:
        options.replay = True
        args.pop(0)
        if not args:
            raise usage()
    if args[:1] == ["--reuse-key"]:
        if len(args) != 1 or options.replay:
            raise usage()
        options.reuse = True
        return
    if args and args[0].split("=")[0] == "--changed":
        if args[0] == "--changed" and len(args) <= 2:
            options.changed = args[1] if len(args) == 2 else "origin/main"
        elif len(args) == 1:
            options.changed = args[0].partition("=")[2]
        if not options.changed or options.changed.startswith("-"):
            raise usage()
        if options.replay:
            raise Failed("--replay requires one or more explicit Lean module roots", 2)
        return
    options.modules = args


READERS = {"bytes": read_bytes, "vg": read_vg, "drop-listings": read_drop_listings, "hol-light": read_hol_light,
           "session": read_session, "lean": read_lean}


def check(name):
    return importlib.import_module(f"prove_lib.{MODULES[name]}")


def everything(options):
    lean = check("lean").Lean(options)
    # Its cheap checks first.
    lean.check_sources()
    check("bytes").main(options)
    check("hol-light").main(options)
    spec = check("spec-tests")

    def specs():
        spec.spec_tests()
        spec.model_tests()

    lean.prove(specs)


def main(args):
    try:
        host.on_signals()
        options = parse(args)
        host.check_counts()
        os.chdir(ROOT)
        # A Git hook's repository-local variables would redirect the fixture and
        # cache repositories to the caller's worktree.
        for name in capture(["git", "rev-parse", "--local-env-vars"]).split():
            os.environ.pop(name, None)
        OUT.mkdir(parents=True, exist_ok=True)
        if options.key_only:
            # The key alone on stdout, which callers capture: what the checks print
            # goes to stderr.
            options.key_file = os.fdopen(os.dup(1), "w")
            os.dup2(2, 1)
        if options.only:
            check(options.only).main(options)
        else:
            everything(options)
        return 0
    except Failed as error:
        host.stop_all()
        if str(error) == USAGE:
            print(USAGE, file=sys.stderr)
        elif str(error):
            host.say(error)
        return error.status
    except BaseException:
        host.stop_all()
        raise
