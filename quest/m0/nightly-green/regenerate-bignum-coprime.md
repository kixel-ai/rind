# [XS] Update parse-asm to match bignum_coprime's u64 return type

## Goal

`admin/regenerate` and `.github/workflows/regenerate.yml` pass cleanly on `main` by updating `admin/parse-asm/driver.rsa.py` so the generated `rind/src/low/x86_64/bignum_coprime.rs` and `rind/src/low/aarch64/bignum_coprime.rs` match the `-> u64` (`ret`) signature committed on `main`.

Non-goals: changing `bignum_coprime`'s runtime behavior, callers, or Lean proofs.

## Plan

Planned 2026-12-12 (maintainer, `/quest-plan`): ✅ fix the generator drift in `m0` so nightly `regenerate.yml` goes green (rejected: dropping). Culprit PR: [kixel-ai/rind#1822](https://github.com/kixel-ai/rind/pull/1822), which changed `bignum_coprime` from `-> bool` (`ret > 0`) to `-> u64` (`ret`) in both generated files without updating the generator; observed failing on [run 48956970897](https://github.com/kixel-ai/rind/actions/runs/48956970897).

- Update both `bignum_coprime` entries in `admin/parse-asm/driver.rsa.py` (x86_64 at lines 318–319 and aarch64 at lines 564–565) from `return_value=("u64", "ret", "ret > 0")` / `-> bool` to `return_value=("u64", "ret", "ret")` / `-> u64`.
- Run `nix develop .#regenerate --command admin/regenerate` and verify zero diff against committed files and that `just ci` passes.
