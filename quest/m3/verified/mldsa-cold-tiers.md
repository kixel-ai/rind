# [L] ML-DSA is proven on x86_64 without AVX2 and the portable backend

## Goal

ML-DSA-44, ML-DSA-65, and ML-DSA-87 earn `benchmarks/verified.toml`'s strict `✓` on x86_64 without AVX2 and the portable backend (`--cfg rind_portable`), proving rind's Rust port of `mldsa-native`'s portable polynomial arithmetic (`rind/src/low/generic/mldsa_poly.rs`) in Lean via Aeneas against FIPS 204 and composing it with `MlDsaApi` and `MlDsaSignApi`. (ARMv7 ML-DSA is split into [verified-armv7/mldsa](/quest/m3/verified-armv7/mldsa.md) so these tiers are not blocked behind armv7's Keccak proof.)

## Plan

Decided 2026-12-11 (maintainer, `/quest-plan`): ✅ add explicit cold-tier PQ proof quests under `m3/verified/` so post-quantum verification covers every shipped backend, not only hot x86_64/aarch64 tiers (rejected: deferring cold-tier PQ proofs indefinitely).

### Progress

- [Portable arithmetic](https://github.com/kixel-ai/rind/pull/1850) proved Montgomery reduction, pointwise product and multiply-accumulate, reduction, `caddq`, `chknorm`, `nttunpack`, `decompose`, `use_hint`, and `polyz_unpack` on x86_64 in `Rind/X86_64/MlDsaPortable.lean`.
- [Portable transforms](https://github.com/kixel-ai/rind/pull/2313) translated the counted `mldsa_ntt` and `mldsa_intt` loops on x86_64. `Rind/X86_64/MlDsaPortableNtt.lean` proves FIPS 204 Algorithms 41 and 42 in natural order, with the inverse Montgomery factor and the AVX2 wrapper bounds. Its `natural` reading is definitionally the wrappers' `toPoly`.
- Conditional x86_64 routine compositions for AVX2 and the portable backend are in [PR #2327](https://github.com/kixel-ai/rind/pull/2327) for NTT, inverse NTT, NTT unpack, pointwise multiplication, reduction, canonicalization, norm checks, and signature coefficient unpacking.

### Remaining work

- Finish the x86_64 `!avx2` composition through `MlDsaRoutines`, `MlDsaApi`, and `MlDsaSignApi` as ML-KEM does. `MlDsaRoutines.layout` now provides the conditional NTT-domain layout. The remaining API theorem graph still needs to consume it, along with the still-undispatched rejection and multiply-accumulate wrappers.
- Prove the `Portable` target (`--cfg rind_portable`) over `Rind/Portable/Keccak.lean`, reusing the portable theorems through `admin/prove`'s copy.
- Pin the top-level theorems in `Rind/{X86_64,Portable}/Axioms.lean`, update `benchmarks/verified.toml`, `ALGORITHMS.md`, and `proofs/README.md`, and run `admin/bench-report render`.

## Related

- [ARMv7 ML-DSA is proven](/quest/m3/verified-armv7/mldsa.md) - reuses these portable `mldsa_poly` proofs on armv7 once armv7 Keccak-f[1600] lands
