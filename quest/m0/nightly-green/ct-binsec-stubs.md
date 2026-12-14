# [S] ct-binsec passes on x86_64 and aarch64 ML-DSA-87

## Goal

`.github/workflows/ctgrind.yml`'s `binsec (x86_64)`, `profile (opt-z)`, and `binsec (aarch64)` jobs pass on `main` without skipping a secret-handling harness or weakening `checkct`.

Non-goals: upgrading BINSEC upstream or relaxing constant-time checks on secret-handling paths.

## Plan

Decided 2026-12-06 (maintainer, `/quest-import` settling [kixel-ai/rind#1605](https://github.com/kixel-ai/rind/issues/1605)): ✅ add branch-free AVX2 DBA stubs in `admin/ct-binsec` (rejected: adding `family19h` to `UNDECODED` to skip AVX2 Edwards and relying on `ctgrind` alone).

- **x86_64 (`opt-z`, [#1605](https://github.com/kixel-ai/rind/issues/1605)):** The harnesses #1605 failed on, `ct_binsec_frost` and `ct_binsec_oprf`, and the secret AVX2 `edwards25519_mul` they reached are gone with [kixel-ai/rind#1813](https://github.com/kixel-ai/rind/pull/1813). Rerun `binsec (x86_64)` and `profile (opt-z)`; for any undecoded AVX2 instruction a remaining harness still reaches (such as an `opt-z` shuffle like `vpermd`), add an exact, branch-free BINSEC DBA stub in `admin/ct-binsec` (`STUBS["x86_64"]`) rather than skipping the call, and document it in `UPSTREAM.md`.
- **aarch64 (`mldsa_87`, [#1606](https://github.com/kixel-ai/rind/issues/1606)):** Culprit PR: [kixel-ai/rind#1521](https://github.com/kixel-ai/rind/pull/1521) (index-loop reshape in `rind/src/mid/mldsa.rs` causing LLVM to emit `umaxp`). Add a branch-free (expression-level `ite`/mask, never statement-level `if ... then ... else ... end`, so `checkct` does not false-flag secret operands) `umaxp` DBA stub to `STUBS["aarch64"]` in `admin/ct-binsec`, document it in `UPSTREAM.md`, and verify `ct_binsec_mldsa_87` on aarch64.
- Add unit tests for the new stubs' generated DBA and confirm `admin/ct-binsec` passes on both x86_64 (default and `opt-z`) and aarch64.

## Hosts

- linux - `admin/ct-binsec` requires Linux with BINSEC and gdb on x86_64 and aarch64

## Closes

- [#1605](https://github.com/kixel-ai/rind/issues/1605)
- [#1606](https://github.com/kixel-ai/rind/issues/1606)
