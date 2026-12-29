"""`admin/prove drop-listings`: the proofs' copy of the release build's drop code."""

from __future__ import annotations

import re
import shutil
import tempfile
from pathlib import Path

from prove_lib import asm, cargo, host, lake
from prove_lib.asm import Build
from prove_lib.host import ROOT, Failed, python
from prove_lib.isa import drop_glue, drop_glue_object

DIR = Path(".tmp/drops")
ARCHES = ("aarch64", "x86_64")
PROOFS = Path("proofs/Rind/Drop")
LISTINGS = [PROOFS / f"{target}Listing.lean" for target in ("Aarch64", "X86_64")]
# What explores the certificates, whose own imports from elsewhere must exist.
EXPLORERS = [Path("proofs/verified-garbage/RindIsa/Drop.lean"), *(PROOFS / f"{name}.lean" for name in (
    "Explore", "Heap", "Blocks", "Tagged", "Aarch64Ops", "Aarch64", "X86_64Ops", "X86_64", "X86_64Zero"))]


def main(options):
    """Update the proofs to the drop code of rind's release builds, which takes no
    judgement, as `admin/drop-listings` describes: the listings, then the
    certificates that `proofs/DropPaths.lean` finds other paths for.

    With `--check`, it only fails if a listing or a size is stale, in seconds, in
    the small `ct-vartime` shell. Each target has its own directory, so they build
    at once and beside a run that holds `scratch`, and it is under Cargo's, so a
    later build recompiles only what changed. `--self-test` tests
    `admin/drop-listings` instead, which needs LLVM, and builds nothing.
    """
    if options.drop_check == "--self-test":
        python("admin/drop-listings-test", asm.tools())
        return
    host.hold("drops")
    asm.tools()
    builds = cargo.link_target(Path.cwd()) / "drop-listings"
    host.each(len(ARCHES), ARCHES, lambda arch: write_code(arch, builds / arch))
    if options.drop_check:
        python("admin/drop-listings", "check", asm.tools(), DIR)
        return
    # What follows may wait hours for `lake` or a Lean slot, and `--check` must not.
    with tempfile.TemporaryDirectory(prefix="run.", dir=DIR) as run:
        run = Path(run)
        for arch in ARCHES:
            host.install(DIR / arch / "code", run / arch / "code")
        host.release("drops")
        update(run)
    host.release("lake")
    host.release_lean_host()


def write_code(arch, out):
    (DIR / arch).mkdir(parents=True, exist_ok=True)
    build = Build(arch, out).make()
    drop_glue_object(build, out / "glue.o")
    if status := drop_glue(build, out / "glue.o", "code", DIR / arch / "code"):
        raise Failed(f"reading {arch}'s drop glue failed", status)


def update(run):
    # Compiling the certificates and the few files of `Rind.Drop` that explore
    # them, and doing so, takes seconds and 3 GiB, so it takes a Lean slot only
    # where what those import from elsewhere has to compile first.
    imports = {module for path in EXPLORERS for module in re.findall(r"^(?:public )?import (?:all )?(\S+)", path.read_text(), re.M)}
    needs = sorted(f"+{module}" for module in imports if not re.fullmatch(r"Rind\.Drop\..*|RindIsa\.Drop", module))
    host.hold("lake")
    if lake.build(["--no-build", *needs], status=True, stdout=host.DEVNULL, stderr=host.DEVNULL):
        # In the order every other run takes them.
        host.release("lake")
        host.hold_lean_host()
        host.hold("lake")
        lake.lean_deps()
    # The listings and certificates change together or not at all, or `--check`
    # would pass on listings whose certificates never followed.
    # `certify` reads the old ones in `run` too, to explain what it refuses.
    for listing in LISTINGS:
        shutil.copy(listing, run)
    try:
        python("admin/drop-listings", "write", asm.tools(), run)
        lake.build(["--log-level=error", "+Rind.Drop.Aarch64Entries", "+Rind.Drop.X86_64Entries"])
        with open(run / "paths", "wb") as paths:
            lake.lean(["--run", "DropPaths.lean", *(ROOT / run / arch / "code" for arch in ARCHES)], stdout=paths)
        python("admin/drop-listings", "certify", asm.tools(), run)
    except BaseException:
        for listing in LISTINGS:
            shutil.copy(run / listing.name, listing)
        raise
