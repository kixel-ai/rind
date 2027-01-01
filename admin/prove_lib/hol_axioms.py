"""The Lean axioms that `admin/hol-axioms` generates from HOL Light theorems'
statements, which `admin/prove bytes` checks."""

from __future__ import annotations

import filecmp
import os
import sys
import time
from pathlib import Path

from prove_lib import hol, host
from prove_lib.host import OUT, ROOT, Failed, capture, run, say
from prove_lib.keys import expand, shell

DIR = OUT / "hol-axioms"
UPSTREAM = Path(".tmp/upstream")
MLKEM_NATIVE = UPSTREAM / "mlkem-native/proofs/hol_light"
# What prints the statements, whose keys these are in.
PRINTER = ("admin/prove_lib/hol.py", "admin/prove_lib/hol_axioms.py")


def fork_unchanged(fork, name):
    """Check that rind's fork of the upstream `name` (as `admin/upstream` names it)
    is upstream's tree at the base its RIND.md names but for the files RIND.md
    lists as changed, comparing the files Git tracks, so the theorems rind takes
    from it are about upstream's definitions."""
    run(["admin/upstream", name])
    upstream = UPSTREAM / name
    files = {file.removeprefix(f"{fork}/") for file in capture(["git", "ls-files", "--", fork]).splitlines()} - {"RIND.md"}
    files |= set(capture(["git", "-C", upstream, "ls-files"]).splitlines())

    def same(file):
        ours, theirs = fork / file, upstream / file
        return ours.is_file() and theirs.is_file() and filecmp.cmp(ours, theirs, shallow=False)

    changed = {file for file in files if not same(file)}
    listed = set(hol.changed_in_fork(fork))
    if changed != listed:
        differing = "\n".join([*(f"-{file}" for file in sorted(listed - changed)), *(f"+{file}" for file in sorted(changed - listed))])
        raise Failed(f"{fork}/RIND.md lists other files (-) than those (+) that differ from {name} at its base:\n{differing}")


def check(cache, routine="", cached=False):
    """Check the Lean axioms `admin/hol-axioms` generates from the statements of
    the HOL Light theorems `admin/hol-axioms.toml` cites against the committed
    files, on every run.

    The statements are cached under a key that hashes the printing program with
    every file it loads inlined, rind's fork of s2n-bignum, whose sources the
    objects it reads assemble from, and the derivations of the dev shell's tools
    that print them: HOL Light, its OCaml, and the assemblers, `statementTools`
    in flake.nix. An edit to the rest of the shell keeps them. The comparison
    runs on a cache hit too, so an edit to a generated file alone still fails.
    Each printing program's key goes on its own line of
    `.tmp/prove/keys/hol-axioms`, which the prove workflow's `bytes` job reads to
    save the entries on hosted runners, which have no artifact cache.

    With `routine`, only the axioms about it, from the programs that print what
    they cite. With `cached`, a program whose statements are not cached fails
    the run rather than printing them.
    """
    begin = time.monotonic()
    # The generator cites upstream's proof files, and the fork's where its
    # RIND.md lists them, which `hol_light.Target.fork` checks, so the fork may
    # change only those.
    fork_unchanged(hol.FORK, "s2n-bignum")
    host.fresh(DIR)
    generated = hol.generated(DIR)
    (generated / "s2n_bignum").symlink_to(ROOT / hol.FORK)
    (generated / "mlkem_native").symlink_to(ROOT / MLKEM_NATIVE)
    scope = ["--routine", routine] if routine else []
    run(["admin/hol-axioms", "program", DIR, *scope])
    common = shell("hol-light", "statementTools") + "\n" + host.files_hash([hol.FORK, *PRINTER])
    printers = {}
    for source in sorted(DIR.glob("axioms_*.ml")):
        name = source.stem
        (DIR / name).mkdir()
        hol.inline(DIR, name, dest=f"{name}/{name}-inlined.ml", path=f"{ROOT / generated}:{ROOT / hol.FORK}")
        inputs = common
        if name.endswith("_mlkem_native"):
            inputs += host.files_hash(["admin/import-mlkem-native", MLKEM_NATIVE])
        inputs += host.rooted_hash([DIR / name / f"{name}-inlined.ml"])
        printers[name] = f"hol-axioms-{host.sha256(inputs)}"
    missing = []

    def make(name):
        if cached:
            missing.append(name)
            raise Failed(f"{name} has no cached statements")
        print_statements(DIR / name, name)

    # Each printer works in its own directory, since each writes
    # `statements.json` to its working directory. A compile peaks near 4 GiB and
    # a run near 2 GiB, so each takes 4 GiB of the run's memory budget: three on
    # a hosted runner's 16 GiB.
    errors = host.together(host.jobs_fitting(4, 0, 4), [
        lambda name=name, key=key: cache.get(key, DIR / name / "statements", lambda: make(name))
        for name, key in printers.items()], keep_going=True)
    # In the programs' order, so the comparison reads the same file whichever
    # finished first; a key only for a printer that passed, whose entry the
    # workflow saves even when another failed.
    passed = [name for name, error in zip(printers, errors, strict=True) if not error]
    if not routine:
        keys = OUT / "keys/hol-axioms"
        keys.parent.mkdir(parents=True, exist_ok=True)
        keys.write_text("".join(f"{printers[name]}\n" for name in passed))
    for error in filter(None, errors):
        say(str(error))
    if missing:
        raise Failed("the generated axioms are unchecked, since printing those statements takes tens of minutes: run `just prove-bytes`, "
                     "which checks everything and caches them on this host, or check the branch on a runner with "
                     "`gh workflow run prove.yml --ref <branch> -f jobs=bytes`")
    if any(errors):
        raise Failed("a HOL Light statement printer failed")
    statements = DIR / "all-statements.json"
    statements.write_bytes(b"".join(Path(path).read_bytes() for path in [
        *expand(["proofs/hol-light/*/statements.json"]), *(DIR / name / "statements/statements.json" for name in passed)]))
    printed = time.monotonic()
    if routine:
        run(["admin/hol-axioms", "check", statements, *scope])
        return
    run(["admin/hol-axioms", "check", statements, DIR / "lean"])
    run(["admin/test-hol-axioms", statements])
    say(f"HOL Light statements printed in {printed - begin:.0f} s, checked in {time.monotonic() - printed:.0f} s")


def print_statements(directory, name):
    """Assemble each object the program `<name>-inlined.ml` in `directory` names,
    then compile and run it there and put its `statements.json` in its cache
    directory."""
    program = directory / f"{name}-inlined.ml"
    if name.endswith("_mlkem_native"):
        # Some proof comments quote another project's object paths.
        arch = name.removeprefix("axioms_").removesuffix("_mlkem_native")
        for source in hol.objects_named(program, arch, "o"):
            hol.assemble(arch, MLKEM_NATIVE / f"{source.removesuffix('.o')}.S", directory / source)
    else:
        for source in hol.s2n_objects(program):
            hol.s2n_object(directory, source)
    start = time.monotonic()
    hol.compile(directory, name)
    compiled = time.monotonic()
    log = directory / f"{name}.log"
    with open(log, "wb") as output:
        status = host.status_of([f"./{name}.native"], cwd=directory, stdout=output, stderr=output)
    if status:
        print(*log.read_text(errors="replace").splitlines()[-40:], sep="\n", file=sys.stderr)
        raise Failed(f"{name} exited {status}", status)
    say(f"{name} compiled in {compiled - start:.0f} s, printed in {time.monotonic() - compiled:.0f} s")
    os.rename(directory / "statements.json", directory / "statements/statements.json")
    # Tells the prove workflow this run printed them, so it saves them.
    (DIR / "printed").touch()
