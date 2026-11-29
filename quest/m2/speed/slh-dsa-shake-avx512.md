# [M] SLH-DSA SHAKE sets run eight-way AVX-512 Keccak-f

## Goal

SLH-DSA SHAKE parameter sets run eight lanes at a time on x86_64 CPUs with AVX-512 (behind `HaveAvx512Vl`) using rind's already-proven 8-way AVX-512 Keccak-f (`proofs/Rind/X86_64/Keccak8Avx512.lean`), closing the ~1.8-2.5x gap against 4-way batching.

## Plan

- `rind/src/mid/slhdsa.rs` already defines `MAX_LANES = 8` and asserts `(1 << HP) >= 8 && (1 << A) >= 8`, but hardcodes `lanes = 4` (`shake256_x4`) for all SHAKE parameter sets.
- Wire an 8-way SHAKE256 path in `mid/slhdsa.rs` over `low::x86_64::sha3_keccak8_f1600` (`rind/src/low/x86_64/sha3_keccak8_f1600.rs:18`), gated on the same `HaveAvx512Vl` feature check that 8-way Keccak-f already uses; add no Intel CPU-model exclusion: the 2026-11-15 decision is to measure one first, and with no affected host to measure on, rind runs its 512-bit kernels on Intel's downclocking cores unmeasured, as PLATFORMS.md says.
- Keep the 8-way driver Aeneas-friendly so `/quest/m4/verified/slh-dsa.md` composes directly with `Rind/X86_64/Keccak8Avx512.lean` without adding unproven assembly.
- Benchmark all SLH-DSA SHAKE parameter sets on Zen 5 (`fedora`), and verify with ACVP, Wycheproof, `ctgrind`, and `admin/ct-sde`.

## Related

- [SLH-DSA SHAKE on x86_64 uses XKCP's four-way AVX2 Keccak-f](/quest/m4/pq/slh-dsa-shake-x86.md) - covers the 4-way AVX2 tier where AVX-512 is absent or downclocked
- [SLH-DSA (FIPS 205) is proven](/quest/m4/verified/slh-dsa.md) - proves `mid/slhdsa.rs` end to end in Lean
