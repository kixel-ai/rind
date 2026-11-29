# [M] Variable-time multi-scalar multiplication for VOPRF, ECVRF, and FROST

## Goal

Public verification in VOPRF (batch DLEQ), ECVRF, and FROST runs ~30-50%+ faster by replacing serial constant-time `Point::mul` calls and per-term field inversions with shared-doubling variable-time multi-scalar multiplication (MSM), proven in Lean via Aeneas over s2n-bignum's point routines.

## Plan

- `rind/src/mid/p256.rs` (`public_mul_sum`), `mid/p384.rs`, `mid/p521.rs`, `high/vrf.rs`, and `high/oprf/voprf.rs` currently compute public multi-scalar sums by running separate constant-time scalar multiplications (even on ECVRF's 128-bit public challenge `c`) with a full field inversion per term.
- Implement variable-time Straus/Shamir (2-3 terms, using short-scalar bounds where available) and Pippenger (for larger VOPRF and FROST verification batches) over the existing proven s2n-bignum point addition and doubling routines with a single final inversion, gated strictly to public inputs (`low::ct::public_slice` / public verification paths only; never called on secret scalars).
- Prove the MSM routines in Lean via Aeneas over s2n-bignum's point-operation axioms, mirroring `proofs/Rind/X86_64/Ed25519Msm.lean`, so `/quest/m4/verified/protocols-vrf-oprf-frost.md` composes directly on top.
- Benchmark ECVRF verify, VOPRF verify (single and batch), and FROST verify on x86_64 and aarch64, and check with `ctgrind` that no secret input ever enters the variable-time MSM paths.

## Related

- [ECVRF, OPRF/VOPRF, and FROST are proven](/quest/m4/verified/protocols-vrf-oprf-frost.md) - composes the MSM proofs into end-to-end protocol proofs
- [ristretto255 variable-base multiplication uses AVX2](/quest/m2/speed/ristretto255-avx2.md) - covers single-scalar ristretto255 speed
