# [L] Check the AArch64 instruction inventory and its encoded words

## Goal

The AArch64 `admin/prove vg` run checks an explicit inventory of ungrounded
instruction forms against both the programs rind proves and VG's imported
routines. Every eligible form stays in cosimulation. Detect new and stale
forms and disagreement between the model's encoder and VG's machine code.

## Plan

First part of the [Arm ASL work](/quest/m2/tcb/sail-lean-aarch64.md)
revised on 2026-12-12. Use the functions and inline blocks of
`RindIsa/Proven.lean` and the transitive AArch64 roots of `admin/import-vg`
with `admin/vg-bytes`. Keep VG instructions with the same printed text
distinct in the inventory, and name branch, frame and layout cases. Check
mutated input and document the boundary in the TCB ledger. No form is
grounded until its decode-and-execute theorem lands.
