# [L] Prove AArch64 eight-limb Montgomery squaring and dispatch in Lean

## Goal

Prove `__bn_sqr8x_mont` with its constant-time trace and `16k + 128` byte stack frame. Join all three paths under the current `BN_MUL_MONT_SUBROUTINE_CORRECT` hypotheses, including `2 ≤ k < 2^58`, the Montgomery inverse condition, 16-byte stack alignment, disjointness and return of 1.

## Plan

Generate `mul_mont_spec_generated` from the joined Lean theorem and keep the existing `mul_mont_spec` contract. Verify Linux and Apple bytes and add `admin/prove vg` cosimulation before deleting the HOL Light proof, object catalog entry, generator entry and statement snapshot. Retire the AArch64 bignum migration tracker in the same PR.

## Required

- [Four-limb multiplication](/quest/m3/verified/hol-light-to-lean/aarch64-bn-mul-mont-4x.md) - supplies the multiply theorem for the dispatch join
