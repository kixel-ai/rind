# [L] ML-DSA is proven on x86_64 without AVX2 and the portable backend

## Goal

ML-DSA-44, ML-DSA-65, and ML-DSA-87 earn `benchmarks/verified.toml`'s strict `✓` on x86_64 without AVX2 and the portable backend (`--cfg rind_portable`), proving rind's Rust port of `mldsa-native`'s portable polynomial arithmetic (`rind/src/low/generic/mldsa_poly.rs`) in Lean via Aeneas against FIPS 204 and composing it with `MlDsaApi` and `MlDsaSignApi`. (ARMv7 ML-DSA is split into [verified-armv7/mldsa](/quest/m3/verified-armv7/mldsa.md) so these tiers are not blocked behind armv7's Keccak proof.)

## Plan

Decided 2026-12-11 (maintainer, `/quest-plan`): ✅ add explicit cold-tier PQ proof quests under `m3/verified/` so post-quantum verification covers every shipped backend, not only hot x86_64/aarch64 tiers (rejected: deferring cold-tier PQ proofs indefinitely).

Done in [#1850](https://github.com/kixel-ai/rind/pull/1850): x86_64's extraction translates `low::generic::mldsa_poly`'s routines but the NTTs, rewritten as counted loops, and `Rind/X86_64/MlDsaPortable.lean` proves, on no axiom, the Montgomery reduction, pointwise product and multiply-accumulate, reduction, `caddq`, `chknorm`, `nttunpack`, `decompose`, `use_hint`, and `polyz_unpack` against the statements `Rind/X86_64/MlDsaRoutines.lean`'s AVX2 wrapper specs make, in natural order.

What remains:

- Rewrite `mldsa_ntt` and `mldsa_intt` as counted loops (as `mlkem_poly`'s `ntt_layer`), translate them on x86_64, and prove them against FIPS 204's `NTT` and `NTT⁻¹` (Algorithms 41 and 42, `Rind/MlDsaNtt.lean`), with the output bounds the AVX2 specs give.
- Compose for x86_64 `!avx2` as ML-KEM does: replace the `HasAvx2` hypothesis of `MlDsaRoutines`' wrapper specs and the API theorems above them with a conditional NTT-domain layout (`nttunpackUnorder` with AVX2, identity without, as `MlKemLayout.Simd`), and prove each wrapper spec in both branches from s2n-bignum's contracts and `MlDsaPortable`'s theorems.
- Prove the `Portable` target (`--cfg rind_portable`) over `Rind/Portable/Keccak.lean`, reusing the portable theorems through `admin/prove`'s copy.
- Pin the top-level theorems in `Rind/{X86_64,Portable}/Axioms.lean`, update `benchmarks/verified.toml`, `ALGORITHMS.md`, and `proofs/README.md`, and run `admin/bench-report render`.

## Related

- [ARMv7 ML-DSA is proven](/quest/m3/verified-armv7/mldsa.md) - reuses these portable `mldsa_poly` proofs on armv7 once armv7 Keccak-f[1600] lands
