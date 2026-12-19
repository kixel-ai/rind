# [L] Share and prove AVX-512 IFMA Curve448 basepoint multiplication for X448 and Ed448

## Goal

Share a single dispatched Curve448 basepoint multiplication between X448 and Ed448 on `x86_64`, prove its AVX-512 IFMA table conversion, constant-time selection, comb loop, and dispatch against the untwisted projective-point contract, and enable it for X448 after paired ctgrind, SDE, and benchmark verification.

## Plan

Temporary-branch paired `swole` measurements during [kixel-ai/rind#2160](https://github.com/kixel-ai/rind/pull/2160) compared the portable X448 comb against Ed448's `basepoint_mul_ifma_inner` with CPU and MCDT guards preserved: key construction improved by −38.78% on Ryzen 9 9950X (25.33 → 15.51 µs; −8.96% full exchange) and −40.04% on Xeon 6973P-C (57.41 → 35.08 µs; −8.44% full exchange), at a +62,696 B X448-only stripped release binary cost (+46,216 B `.rodata`; +288 B and zero extra `.rodata` when both X448 and Ed448 are linked).

Decided 2026-12-17 (maintainer, `/quest-import`): ✅ enable AVX-512 IFMA Curve448 basepoint multiplication for X448 once shared and proven — the >10% key-construction speedup outweighs the +63 kB X448-only binary size once proven and split cleanly on `cpu = ["avx512ifma"]` if hand-modelled SIMD keeps the IFMA tier at `?` (rejected: keeping X448 portable-only on AVX-512 IFMA CPUs; shipping the IFMA path unproven for X448).

- Keep [kixel-ai/rind#2160](https://github.com/kixel-ai/rind/pull/2160)'s portable comb as the baseline while sharing `rind/src/low/x86_64/curve448_ifma.rs`'s dispatched basepoint multiplication (migrated to assembly in [simd-curves](/quest/m1/foundations/simd-to-asm/simd-curves.md), maintainer 2026-12-18) between X448 and Ed448, returning untwisted projective coordinates `(X, Y, Z)`. Keep CPU and MCDT guards, Ed448 encoding, and variable-base X448 agreement unchanged.
- Prove the AVX-512 IFMA table conversion, constant-time selection, comb loop, and runtime dispatch against the shared untwisted projective-point contract (`UntwProjRepr`, reusing RFC 7748 equivalence including the exceptional zero case) without adding `Simd.lean` hand-models. Also discharge Ed448's existing `IfmaDispatchValid` premise on the IFMA path and retain all existing X448 and DHKEM proofs.
- Exercise both the forced portable fallback and eligible AVX-512 IFMA path under `admin/ctgrind`, Intel SDE, and the RFC 7748 and 4L test suites.
- Repeat paired `swole` measurements against `main` through `PrivateKey::from_scalar` and full exchanges with the `x448` benchmark (superseding #2160's temporary-branch numbers), and record X448-only and dual-algorithm binary sizes.
- Update `benchmarks/verified.toml`: if hand-modelled SIMD keeps the IFMA tier at `?` (`status = "assumed"`), split `x448-ecdh` on `cpu = ["avx512ifma"]` vs `["!avx512ifma"]` so non-IFMA `x86_64` keeps `✓`, coordinating with [fast-unproven-splits](/quest/m1/proof-feature/fast-unproven-splits.md) and `feature = "proof"` rules if applicable.

## Closes

- [#2161](https://github.com/kixel-ai/rind/issues/2161)

## Related

- [Replace x86_64 AVX2 Ed25519 MSM and AVX-512 IFMA Curve448 intrinsics with assembly](/quest/m1/foundations/simd-to-asm/simd-curves.md) - replaces the Rust AVX-512 IFMA intrinsics in `curve448_ifma.rs` with assembly
- [Ship deferred high-win speedups behind non-proof feature gate](/quest/m1/proof-feature/fast-unproven-splits.md) - coordinates proof-feature and verified.toml tier splits if ungrounded AVX-512 IFMA ISA forms keep the IFMA tier at ?
