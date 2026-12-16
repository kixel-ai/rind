# [L] Collapse per-routine FFI axioms into one ABI axiom per calling convention

## Goal

Replace the ~80+ per-routine FFI axioms bridging Aeneas-translated Rust wrappers to Lean-verified assembly (`Vg*_ffi`, `VpaesFfi`, `GhashSsse3Ffi`, `AesCbcVaesFfi`, `ChaCha20Poly1305`, and Rind's `Generated/` Lean assembly wrappers) with one parameterized ABI soundness axiom per calling convention (`sysv_x86_64_call`, `aapcs64_call`), making every individual routine's wrapper contract a kernel-checked Lean theorem.

## Plan

- Define one minimal, auditable calling-convention axiom per architecture (`sysv_x86_64_call` for x86_64 System V and `aapcs64_call` for AArch64 AAPCS64) stating that an `extern "C"` call from Aeneas's Rust wrapper invokes the linked machine code whose emitted bytes match the routine's Lean program, passing arguments and returning outputs per the ABI on disjoint memory and valid stack space.
- Refactor `admin/vg-bridges` and `admin/assembly-wrapper-bindings` to emit kernel-checked Lean **theorems** instantiating the shared ABI axiom (instead of one `axiom` declaration per routine).
- Retire the per-routine FFI axioms from `proofs/allowed-axioms.jsonl` and `admin/ledger`, cutting the non-HOL-Light axiom surface from ~80+ declarations down to two auditable ABI axioms.
- Where small `fiat-crypto` field operations (`add`, `sub`, `opp`, `selectznz`, `carry`, `relax`) can be discharged directly over Aeneas-translated Rust in Lean with `omega`/`bv_decide`, prove them as theorems too and drop their Coq restatement axioms.

## Related

- [Imported theorems' axioms are generated, not hand-restated](/quest/m2/verified/axiom-generation/README.md) - covers statement generation for remaining external-prover axioms
- [Quarantine Rind's proof foundations under proofs/Foundations/](/quest/m1/foundations/quarantine-layout.md) - houses the remaining two ABI axioms under `proofs/Foundations/Axioms/`
