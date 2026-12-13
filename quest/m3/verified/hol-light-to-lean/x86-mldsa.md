# [L] Prove x86_64 ML-DSA pointwise arithmetic in Lean

## Goal

Port `mldsa_pointwise.ml` and `mldsa_pointwise_acc_l{4,5,7}.ml` with their library and qdata proofs onto the byte-checked x86_64 programs.

## Plan

Reuse the existing leakage proofs. Keep the signed coefficient bounds, Montgomery residues, input aliasing and table checks. Remove the common HOL Light helpers only after both architectures have migrated.
