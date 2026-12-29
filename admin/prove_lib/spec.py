"""`admin/prove spec-tests`, `spec-server` and `model-check`: tests of the Lean
specs and models the proofs trust, by running them."""

from __future__ import annotations

import os

from prove_lib import cargo, host, lake, lean
from prove_lib.host import ROOT, capture, run
from prove_lib.lake import PROOFS

SPEC = PROOFS / "spec"
BIN = PROOFS / ".lake/build/bin"
# The executables that run models of Rust, one a translation, since any two of
# those name some instances alike, and their roots.
MODELS = {"model-check": "Rind.SpecTest.ModelCheck", "portable-check": "Rind.SpecTest.PortableCheck",
          "mcu-check": "Rind.SpecTest.McuCheck"}


def main(options):
    if options.only == "spec-server":
        build_server()
        host.release("lake")
    elif options.only == "model-check":
        run(["admin/lean-copies"])
        host.hold("lean")
        # Only the translations that the executable models import.
        lean.translate(list(MODELS.values()), full=False)
        model_tests()
    else:
        spec_tests(options.spec_server)


def build_server():
    """Link the specs into an executable, without Mathlib or Aeneas, keeping Lake
    locked until the caller finishes with it. Only the toolchain is needed, even on
    a clean checkout."""
    host.hold("lake")
    run(["lake", "build", "Rind", "spec-server"], cwd=SPEC)
    lake.olean_audit(["Rind.SpecTest.Server"], cwd=SPEC)
    server = BIN / "spec-server"
    BIN.mkdir(parents=True, exist_ok=True)
    server.unlink(missing_ok=True)
    run(["cp", SPEC / ".lake/build/bin/spec-server", server])
    return server


def build_models():
    lake.lean_deps()
    jobs = host.count("LEAN_NUM_THREADS", lambda: host.jobs_fitting(2, 4, 8))
    lake.build(MODELS, env=dict(os.environ, LEAN_NUM_THREADS=str(jobs)))
    lake.olean_audit(MODELS.values())
    host.release_lean_host()
    print(capture(["admin/spec-tests/check-core-models", "coverage"], input=driver(["--list-core-models"], capture) + "\n"))


def driver(args, call=run, **environment):
    """Run `admin/spec-tests`."""
    target = cargo.link_target(ROOT)
    return call(["cargo", "run", "--release", "--locked", "-q", "-p", "spec-tests", "--", *args],
                env={**os.environ, "CARGO_TARGET_DIR": str(target), **environment})


def spec_tests(linked=None):
    """Test the Lean specs the proofs trust, as `admin/spec-tests` describes, on
    those `proofs/`'s `spec-server` or the binary `linked` holds, which this does
    not rebuild after a spec changes.

    The driver compares the specs with rind on published vectors in
    `thirdparty/vectors/` and `thirdparty/acvp/`, plus rind-ring's NIST RSA-PSS
    vectors, and on `SPEC_TESTS_RANDOM` random inputs from `SPEC_TESTS_SEED`. It
    samples the larger vector files and the slowest specs' vectors unless
    `SPEC_TESTS_FULL` is set, as in the weekly run, which runs every vector the
    driver's filters admit.
    """
    compare(linked or build_server())
    if not linked:
        host.release("lake")


def model_tests():
    """Test the models of Rust the same way.

    The driver's `core` section, in the `models` group, compares `Rind/Core/`'s
    standard-library models with a Rust oracle built with `overflow-checks = true`,
    and needs no Charon toolchain. `build_models` checks each executable model is
    registered. `lean` checks where the models live.
    """
    # On a cache miss lean_deps cleans the directory that holds every binary.
    build_models()
    # HPKE-PQ vectors compose SymCrypt ML-KEM with the executable HPKE schedule.
    server = build_server()
    compare(BIN / "model-check", SPEC_TESTS_SERVER=str(server), SPEC_TESTS_GROUP="models")
    host.release("lake")


def compare(server, **environment):
    full = ["full"] if os.environ.get("SPEC_TESTS_FULL") else []
    driver([server, "thirdparty/vectors", os.environ.get("SPEC_TESTS_SEED") or "1",
            os.environ.get("SPEC_TESTS_RANDOM") or "8", *full], **environment)
