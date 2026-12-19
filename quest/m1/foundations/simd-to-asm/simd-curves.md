# [L] Replace x86_64 AVX2 Ed25519 MSM and AVX-512 IFMA Curve448 intrinsics with assembly

## Goal

`rind/src/low/x86_64/edwards25519_msm_avx2.rs` and `rind/src/low/x86_64/curve448_ifma.rs` use no `core::arch` SIMD intrinsics: the AVX2 Ed25519 double-scalar multiplication (verification) runs assembly checked by `admin/prove bytes` and `admin/apple-bytes` with Lean functional proofs (retiring the `edwards25519_msm_avx2` hand-model entries in `proofs/Rind/X86_64/FunsExternal.lean`), the AVX-512 IFMA Curve448 basepoint multiplication runs `global_asm!` checked by `admin/prove bytes`, `admin/apple-bytes`, `admin/ctgrind`, and Intel SDE (leaving its Lean `UntwProjRepr` functional and leakage proof and X448 sharing to [x86-x448-ifma-base-mul](/quest/m5/speed/x86-x448-ifma-base-mul.md)), and the AVX-512 IFMA Ed448 verifier (`ed448_verify_ifma_inner` / `ed448_verify_vartime_ifma`) either runs `global_asm!` checked by `admin/prove bytes` and `admin/apple-bytes` or retires to the generic verifier if benchmarks stay within `AGENTS.md`'s 3% speed budget, eliminating all `Simd.lean` dependencies from both curve backends.

## Plan

Decided 2026-12-18 (maintainer, `/quest-plan`): ✅ prefer audited upstream assembly where available within 3%, write minimal `global_asm!` routines for gaps, and land in parallel with `x86-kraken-isa-refinement` (rejected: keeping Rust intrinsics with SymCrypt axioms; Lean-generator-only emission; gating on ISA grounding first).

- **AVX2 Ed25519 MSM (`low/x86_64/edwards25519_msm_avx2.rs`):** benchmark whether existing proven scalar/VG/s2n-bignum routines already stay within 3% on Zen 3 / Coffee Lake U0 / AVX2-without-ADX tiers; wherever the 4-way AVX2 field/point kernel retains a >3% win, move its AVX2 SIMD field arithmetic and point step into `global_asm!` (SysV + Win64) proven in Lean against the Edwards25519 verification spec, deleting the `v`/`lanes` transmutes and `edwards25519_msm_avx2` entries in `proofs/Rind/X86_64/FunsExternal.lean`.
- **AVX-512 IFMA Curve448 (`low/x86_64/curve448_ifma.rs`):**
  - Replace the Rust AVX-512 IFMA (`_mm256_madd52*`) basepoint-multiplication field, point-addition, and constant-time table-select intrinsics with `global_asm!` routines (preserving CPU and Intel MCDT guards and existing Ed448 dispatch), leaving the Lean `UntwProjRepr` functional/leakage proof and X448 enabling to [x86-x448-ifma-base-mul](/quest/m5/speed/x86-x448-ifma-base-mul.md) so the two quests do not duplicate work.
  - Handle the IFMA Ed448 verifier (`ed448_verify_ifma_inner` / `ed448_verify_vartime_ifma` and its `Fe4` helpers `tw4_to_projective_niels`, `tw4_neg_niels`, `load_niels4`, `twisted_to_fe4`, `tw4_double`, `tw4_add_niels`): benchmark whether the proven generic verifier stays within 3% on AVX-512 IFMA CPUs; if the IFMA verifier retains a >3% win, move its SIMD Straus loop and helpers into `global_asm!` (SysV + Win64) alongside basepoint multiplication so `curve448_ifma.rs` has zero `core::arch` SIMD intrinsics or `Simd.lean` dependency.
- Verify emitted bytes (`admin/prove bytes`, `admin/apple-bytes`), `admin/prove lean` (for Ed25519 MSM), Wycheproof/RFC 7748/RFC 8032/4L tests, `admin/ctgrind`, `admin/ct-sde`, `admin/ct-vartime`, and paired `swole` benchmarks for Ed25519 verification and Ed448 (signing and verification).

## Related

- [Share and prove AVX-512 IFMA Curve448 basepoint multiplication for X448 and Ed448](/quest/m5/speed/x86-x448-ifma-base-mul.md) - enables the shared assembly kernel for X448 once proven
- [Ground Lean's x86_64 ISA semantics against AeneasVerif/kraken](/quest/m1/foundations/x86-kraken-isa-refinement.md) - grounds x86_64 Lean ISA semantics for `✓`
