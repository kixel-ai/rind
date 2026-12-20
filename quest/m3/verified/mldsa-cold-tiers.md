# [L] ML-DSA is proven on x86_64 without AVX2 and the portable backend

## Goal

ML-DSA-44, ML-DSA-65, and ML-DSA-87 earn `benchmarks/verified.toml`'s strict `✓` on x86_64 without AVX2 and the portable backend (`--cfg rind_portable`), proving rind's Rust port of `mldsa-native`'s portable polynomial arithmetic (`rind/src/low/generic/mldsa_poly.rs`) in Lean via Aeneas against FIPS 204 and composing it with `MlDsaApi` and `MlDsaSignApi`. (ARMv7 ML-DSA is split into [verified-armv7/mldsa](/quest/m3/verified-armv7/mldsa.md) so these tiers are not blocked behind armv7's Keccak proof.)

## Plan

Decided 2026-12-11 (maintainer, `/quest-plan`): ✅ add explicit cold-tier PQ proof quests under `m3/verified/` so post-quantum verification covers every shipped backend, not only hot x86_64/aarch64 tiers (rejected: deferring cold-tier PQ proofs indefinitely).

### Progress

- [Portable arithmetic](https://github.com/kixel-ai/rind/pull/1850) proved Montgomery reduction, pointwise product and multiply-accumulate, reduction, `caddq`, `chknorm`, `nttunpack`, `decompose`, `use_hint`, and `polyz_unpack` on x86_64 in `Rind/X86_64/MlDsaPortable.lean`.
- [Portable transforms](https://github.com/kixel-ai/rind/pull/2313) translated the counted `mldsa_ntt` and `mldsa_intt` loops on x86_64. `Rind/X86_64/MlDsaPortableNtt.lean` proves FIPS 204 Algorithms 41 and 42 in natural order, with the inverse Montgomery factor and the AVX2 wrapper bounds. Its `natural` reading is definitionally the wrappers' `toPoly`.
- Conditional x86_64 routine compositions for AVX2 and the portable backend are in [PR #2327](https://github.com/kixel-ai/rind/pull/2327) for NTT, inverse NTT, NTT unpack, pointwise multiplication, reduction, canonicalization, norm checks, and signature coefficient unpacking.
- [API composition](https://github.com/kixel-ai/rind/pull/2337) covers rejection sampling and multiply-accumulate, key generation, expanded private key loading, signing and verification for all three parameter sets. On x86_64, `RunsSha3` supplies the AVX2 probe result and `MlDsaRoutines.layout` selects the coefficient order. The Portable proof uses the `--cfg rind_portable` translation and portable Keccak. Both targets pin API witnesses and axiom dependencies in `Axioms.lean`.

### Remaining work

- Ground the transitive foundations in audited sources before claiming a strict ✓. The current ML-DSA rows identify `Rind.MlDsaSpec` as unaudited. Check the full dependency graph for each new row, including the parameter and expansion cache models.
- Register the Portable theorem roots and update the x86_64 coverage in `benchmarks/verified.toml` before running a full Lean replay. Review the resulting `benchmarks/lean-proofs.json` evidence, then run `admin/bench-report render`. Scoped module replays alone do not publish new marks.

## Related

- [ARMv7 ML-DSA is proven](/quest/m3/verified-armv7/mldsa.md) - reuses these portable `mldsa_poly` proofs on armv7 once armv7 Keccak-f[1600] lands
