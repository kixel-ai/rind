# [M] Move rind's s2n-bignum fork past the EventJump change

## Goal

The vendored fork includes s2n-bignum's branch-outcome events, with the same event convention in rind's AArch32 model and regenerated HOL Light theorem statements.

## Plan

Merge the base through `aa59eba4`, resolving [s2n-bignum #524](https://github.com/awslabs/s2n-bignum/pull/524) in rind's fork and AArch32 event producers and consumers. Account for the newer HOL Light revision in [#528](https://github.com/awslabs/s2n-bignum/pull/528). Follow `thirdparty/s2n-bignum/RIND.md` to regenerate, run the impacted HOL Light proofs and cosimulation, and check the assembly bytes and Lean axiom declarations. [The December 12 audit](https://github.com/kixel-ai/rind/pull/1882) left the base at `ff331f43`.
