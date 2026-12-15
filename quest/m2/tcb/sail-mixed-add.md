# [L] Prove the AArch64 mixed-addition instruction forms against Sail

## Goal

Extend ArmPilot's encoded-word proofs to the 18 unmarked RindIsa forms
introduced by [P-256 and P-384 mixed addition](https://github.com/kixel-ai/rind/pull/1961).
These include carry and flag operations, register aliases, stack addressing
and paired saves and restores. Their instruction semantics currently rely on
CPU cosimulation.

## Plan

Prove decoding, execution and ordered memory accesses for legal operands,
with successful-step witnesses. Check operand restrictions before grouping
the emitted instructions. Run `admin/prove vg` on AArch64 to check the
updated inventory and retain the hardware comparisons.
