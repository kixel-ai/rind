# [L] Prove x86_64 constant-time comparisons in Lean

## Goal

Port `x86_64/ct_compare_16.ml` and `x86_64/ct_compare_bytes.ml` to Lean for the emitted inline blocks.

## Plan

Keep the zero-result equivalence, byte accumulator bound, zero-length exit, read bounds and exact clobbers. Generate the two wrapper contracts from Lean as for AArch64, accounting for the x86_64 registers and flags.
