# [S] bv_decide's axioms are admitted by what they state, not by their name

## Goal

`#bv_axioms` (`proofs/Rind/Armv7/Axioms.lean`) and `admin/external-kernels`' axiom audit admit an axiom outside the pins only when it states what `bv_decide` adds: `@Eq Bool e true`, where `e` applies `bv_decide`'s compiled LRAT checker (as Lean 4.36's `Lean.Meta.nativeEqTrue` builds it) to a certificate. Today both admit any axiom whose name contains `._native.bv_decide.ax_` exactly once, so an axiom a metaprogram adds under such a name with any type, `False` included, passes both, and both kernels are then allowed it.

## Plan

- Confirm the head constant of `e` in rind's own `bv_decide` axioms (the ones `proofs/Rind/X86_64/Axioms.lean`'s pins list) and require it, plus the name pattern, in both checks.
- `#bv_axioms` reads the axiom's `ConstantInfo.type`; `admin/external-kernels` reads it from the export's axiom record.
- Add a negative fixture to `proofs/ExternalKernelFixture.lean` (and a `#guard_msgs` failure case for `#bv_axioms`): an axiom added through `addDecl` under a `_native.bv_decide.ax_` name with a type other than a checker call is refused.

## Related

- [Compiled .olean and ledger checks audit compiler overrides and kernel bypasses](/quest/m2/confidence/olean-tcb-audit.md) - audits other constructs `addDecl`-style metaprograms can hide
- [kixel-ai/rind#1543](https://github.com/kixel-ai/rind/pull/1543) - CodeRabbit found the name-only exception in `admin/external-kernels`
