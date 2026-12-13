# [L] Prove AArch64 bignum equality and Montgomery multiplication in Lean

## Goal

Port `bignum_eq.ml` and `bn_mul_mont.ml` from `proofs/hol-light/aarch64/` to Lean, including their branch and address traces.

## Plan

For equality keep unequal lengths, including zero, and the inline block's exit before RET. For multiplication preserve the size and Montgomery hypotheses, stack frame and return, and both Apple and Linux byte checks.
