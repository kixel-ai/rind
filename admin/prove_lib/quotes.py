"""`admin/prove quotes`: offline, that the seven Vale, SAW, and NSym axioms'
docstrings quote the vendored excerpts, and that the Rust wrappers call the
routines they bind. The bytes check also compares the excerpts to the Git
objects they come from."""

from __future__ import annotations

from prove_lib.host import run


def main(options=None):
    run(["admin/import-fiat", "--check-proofs"])
    for upstream in ("hacl-star", "aws-lc-verification", "rattle"):
        run(["admin/import-proof-quotes", "--check", upstream])
    run(["admin/proof-quotes", "check"])
