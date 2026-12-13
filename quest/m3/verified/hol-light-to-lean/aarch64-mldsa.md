# [L] Prove AArch64 ML-DSA pointwise accumulation in Lean

## Goal

Prove the results and frames of `mldsa_pointwise_acc_l{4,5,7}.ml` on the programs that `Rind.Aarch64.MlDsaCt` already proves constant-time.

## Plan

Carry a 16-iteration invariant as `aarch64/mldsa_pointwise_acc_lib.ml` does. Keep the input rows free to alias and prove the signed bound as well as the residue. Remove the common HOL Light helpers only after both architectures have migrated.

Reuse the architecture-neutral residue and signed-bound lemma from [x86-mldsa](/quest/m3/verified/hol-light-to-lean/x86-mldsa.md) in `proofs/Rind/S2nMlDsa.lean`.
