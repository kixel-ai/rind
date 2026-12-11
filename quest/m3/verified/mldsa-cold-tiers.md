# [L] ML-DSA is proven on cold tiers (x86_64 without AVX2, armv7, and portable)

## Goal

ML-DSA-44, ML-DSA-65, and ML-DSA-87 earn `benchmarks/verified.toml`'s strict `✓` on x86_64 without AVX2, armv7, and the portable backend (`--cfg rind_portable`), proving rind's Rust port of `mldsa-native`'s portable polynomial arithmetic (`rind/src/low/generic/mldsa_poly.rs`) in Lean via Aeneas against FIPS 204 and composing it with `MlDsaApi` and `MlDsaSignApi`.

## Plan

Decided 2026-12-11 (maintainer, `/quest-plan`): ✅ add explicit cold-tier PQ proof quests under `m3/verified/` so post-quantum verification covers every shipped backend, not only hot x86_64/aarch64 tiers (rejected: deferring cold-tier PQ proofs indefinitely).

- Translate `low::generic::mldsa_poly` (portable NTT, inverse NTT, pointwise multiply/accumulate, Montgomery/Barrett reduction, `caddq`, `chknorm`, `decompose`, `use_hint`, `polyz_unpack`, and rejection sampling) through Aeneas to Lean and prove each routine meets the exact polynomial contracts in `Rind/MlDsaRoutines.lean` (matching the specs s2n-bignum's AVX2/NEON routines satisfy).
- Compose those proofs with the existing `MlDsaApi`, `MlDsaKeyPair`, and `MlDsaSignApi` FIPS 204 theorems for x86_64 `!avx2` (where `mldsa_poly` runs as fallback), `Portable`, and `Armv7` (after armv7 Keccak-f is proven).
- Pin top-level theorems in `Rind/{X86_64,Portable,Armv7}/Axioms.lean`, update `benchmarks/verified.toml`, `ALGORITHMS.md`, and `proofs/README.md`, and run `admin/bench-report render`.

## Required

- [armv7's Keccak-f[1600] is proven](/quest/m3/verified-armv7/keccak.md) - proves the underlying armv7 Keccak-f[1600] sponge for armv7 ML-DSA
