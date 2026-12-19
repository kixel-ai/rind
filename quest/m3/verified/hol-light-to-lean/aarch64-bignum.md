# [XS] Track the AArch64 bignum proof migration

## Goal

Move rind's AArch64 Montgomery multiplication proof to Lean, including its branch and address traces, while preserving the wrapper contract and emitted bytes.

## Plan

Decided with steelhead99x on 2026-12-13 ([PR #1926](https://github.com/kixel-ai/rind/pull/1926)): cite upstream s2n-bignum's proof of its own `bignum_eq` object code (rejected: porting `bignum_eq` to Lean with branch and address traces as part of migrating rind's own proofs). Resize the original [L] quest to an [XS] tracker and three [L] Montgomery children.

### Landed

[PR #1926](https://github.com/kixel-ai/rind/pull/1926) cites upstream s2n-bignum's `BIGNUM_EQ_CORRECT` for AArch64 `bignum_eq`. The theorem ends before RET, where rind's inline block ends. `admin/prove bytes` compares that block to upstream and `admin/apple-bytes` checks Apple's build.

[PR #2098](https://github.com/kixel-ai/rind/pull/2098) proves the generic path and registers all three paths for byte checks and hardware cosimulation. Both architectures now use the same word arithmetic.

[PR #2126](https://github.com/kixel-ai/rind/pull/2126) proves the four-limb path from dispatch through return as `bn_mul4x_mont_correct`, keeping the hypotheses that `x + 32` and `m + 32` do not wrap.

### Remains

Keep the HOL Light proof and binding until the three Lean paths compose into the wrapper contract.

[Lean proves the branch and address traces of `bignum_eq`](/proofs/Rind/Aarch64/BignumEqCt.lean). The [generic s2n-bignum leakage quest](/quest/m3/verified/aarch64-s2n-bignum-leakage.md) tracks the remaining routines.

## Required

- [Eight-limb squaring and dispatch](/quest/m3/verified/hol-light-to-lean/aarch64-bn-mul-mont-sqr8x.md) - proves `__bn_sqr8x_mont`, joins dispatch, and retires HOL Light and this tracker
