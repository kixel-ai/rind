# [L] Ground the AArch64 fallback instructions in Sail

## Goal

Prove encoded-word refinement for the unmarked RindIsa forms added by
[the AArch64 fallback proofs](https://github.com/kixel-ai/rind/pull/1810)
in the [instruction inventory](/proofs/verified-garbage/Cosim/aarch64-inventory.txt).
Keep the CPU and object checks.

## Plan

Extend ArmPilot's pinned Sail slice, operand checks and successful-step witnesses
for the scalar arithmetic, word transfers and frame operations. Relate
`adrOffset` to the relocated ADRP and ADD pair under explicit linker assumptions.
Check the resulting state, next PC and ordered data addresses. Regenerate the
inventory with `admin/prove vg`, check negative cases and replay ArmPilot
with Lean and the independent kernels.
