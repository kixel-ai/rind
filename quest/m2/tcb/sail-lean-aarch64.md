# [XL] Ground the remaining AArch64 instruction models against Arm ASL

## Goal

For the AArch64 instructions rind uses, a successful RindIsa or VG step refines
Arm's decode and execution of the **emitted words**, including the next PC and
the ordered data addresses the leakage model observes. The checked inventory
identifies which forms still depend on cosimulation and why. Keep the hardware
checks, including x86_64. No whole-system or MMU model, and no rewrite of
RindIsa's proof tactics.

## Plan

Decided 2026-12-07 (maintainer, `/quest-plan`): vendor a pinned slice of
Sail's Lean output and verify regeneration. Keep OCaml and Sail off proof
runners (rejected: running Sail on every proof build or dropping the work).

Decided 2026-12-12 (maintainer, /quest-run): adopt quest advise's revisions
(encoded-word forward refinement, checked instruction inventory, a small
pilot before expansion, separate regeneration and Lean-core replay).
Rejected AST-only equality, assuming every fault and upper vector bit
agrees, relying solely on `bv_decide`, treating the axiom ledger as coverage,
and assuming the default Lake build, hosted Lean job or external kernels
already check the slice.

Decided 2026-12-13 (maintainer, /quest-run): pin a separately generated
snapshot and slice it with deterministic Python (rejected: adding OCaml
and Sail to the regeneration shell). The [pilot](/proofs/README.md#the-aarch64-sail-pilot)
covers unshifted ADD immediate and SUBS, unsigned scaled LDR, AESE and
SVE2 XAR on 32-bit elements. Keep its generation checks, axiom pins and
Lean kernel replay as coverage grows.

1. Start with the forms exercised by `RindIsa/Proven.lean` (functions and
   inline blocks) and the AArch64 `admin/import-vg` roots and their callees.
   Use the checked inventory from `admin/prove vg`. VG's cosimulation also
   tests upstream routines rind does not ship. Its few `vg-print` registrations
   alone miss routines such as SHA-1 and SHA-512.
2. Extend the pilot's proofs across the remaining scalar, AdvSIMD, crypto
   and SVE2 forms. For every legal operand, compose `Instr.encode` (including
   `VOp.encode`) or `branchWord` with A64 decode of the actual 32-bit word,
   preserving decode priority and rejecting truncation. Relate `exec`,
   `eval`, VG's `push` and `pop`, and `addrs`. Cover layout sequences and
   branch displacements, including backward branches. Check the relation
   after each step. A proof about one operand or size cannot discharge a
   whole constructor. Keep uncovered cases explicit and cosimulated.
3. Carry the pilot's EL0 relation through frames, accounting for released
   bytes (`lose`) and the model's region metadata. Separate relocated
   `adrSym`, static-table loads (`ldrTbl`/`ldrqTbl` report offsets), alignment
   padding, calls, veneers, returns and barriers from ordinary instructions.
   State the linker, ABI, memory and ordering assumptions they still need.
   Require 16-byte SP alignment where VG assumes it. RindIsa checks it
   on its own SP accesses. Failure on overlap, misalignment, access outside
   `InRegions`, or saturation in `sqdmulh`/`sqrdmulhS` implies nothing
   about hardware faults.
4. Require theorem-backed coverage and negative checks for wrong words,
   state effects and address traces. Replay the complete slice with the
   independent kernels as well as Lean's, accounting for LRAT checker axioms
   (`Lean.ofReduceBool`). Update the instruction-model row in
   `proofs/README.md` to describe only the guarantees actually checked.

## Required

- [Independent Lean kernels](/quest/m1/external-lean-kernels.md) - adds strict replay with `nanoda_bin` and `con-ron`

## Related

- [Vendor and check VG proofs](/quest/m1/vg-proofs/vendor-and-check.md) - proves routines against the models grounded here
