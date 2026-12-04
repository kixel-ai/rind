# [S] Vale's and NSym's axioms quote the statements they restate

## Goal

Each axiom restating a Vale procedure (`X86_64/ValeAesGcm`, 5) or aws-lc-verification's NSym proof (`Aarch64/AwsLc`, 1) quotes, in its docstring, the `requires` and `ensures` it restates, as hand models quote the Rust they model. `admin/prove` fails when a quote no longer matches the source at the revision `admin/import-hacl` or the aws-lc-verification pin names, or when the cited procedure or theorem isn't the routine the wrapper calls. Whether the Lean says no more than the quote stays with review: generating these was rejected (2026-12-04, /quest-plan), since it would take an F* parser and an NSym parser for 6 axioms.

## Plan

- Reuse `admin/prove`'s quote check for hand models, pointed at the vendored or fetched source at the pinned revision.
- A negative test shows the check fails on a quote edited away from the source, and on a citation of another procedure in the same file.
