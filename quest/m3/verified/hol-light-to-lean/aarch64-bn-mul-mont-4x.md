# [L] Prove AArch64 four-limb Montgomery multiplication in Lean

## Goal

Prove `__bn_mul4x_mont` over the registered program, including its Montgomery result, return, `8k + 160` byte stack frame and constant-time trace. Preserve the hypotheses that `x + 32` and `m + 32` do not wrap.

## Required

- [Generic multiplication](/quest/m3/verified/hol-light-to-lean/aarch64-bn-mul-mont-generic.md) - supplies the registered program and shared arithmetic
