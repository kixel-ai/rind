# [XS] Track the AArch64 bignum proof migration

## Goal

Move rind's AArch64 Montgomery multiplication proof to Lean, including its branch and address traces, while preserving the wrapper contract and emitted bytes.

## Plan

### Landed

AArch64 `bignum_eq` cites upstream s2n-bignum's `BIGNUM_EQ_CORRECT`. The theorem ends before RET, where rind's inline block ends. `admin/prove bytes` compares that block to upstream and `admin/apple-bytes` checks Apple's build.

### Remains

Reuse ISA-independent word arithmetic from the x86_64 Montgomery proofs. Keep the HOL Light proof and binding until the three Lean paths compose into the wrapper contract.

## Required

- [Generic multiplication](/quest/m3/verified/hol-light-to-lean/aarch64-bn-mul-mont-generic.md) - proves the generic path and registers the program
- [Four-limb multiplication](/quest/m3/verified/hol-light-to-lean/aarch64-bn-mul-mont-4x.md) - proves `__bn_mul4x_mont`
- [Eight-limb squaring and dispatch](/quest/m3/verified/hol-light-to-lean/aarch64-bn-mul-mont-sqr8x.md) - proves `__bn_sqr8x_mont`, joins dispatch, and retires HOL Light and this tracker
