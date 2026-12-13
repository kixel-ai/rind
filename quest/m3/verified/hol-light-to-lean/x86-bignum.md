# [L] Prove x86_64 Montgomery multiplication and P-256 affine addition in Lean

## Goal

Port `x86_64/bn_mul_mont_nohw.ml` and the two `ecp_nistz256_point_add_affine{x,}.ml` proofs to Lean, including their leakage contracts.

## Plan

Reuse the 4x multiplication proof's frame and probe lemmas where applicable. Cover the different instruction sets of both affine routines and their exceptional inputs under the existing hypotheses.
