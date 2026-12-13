# [XL] Prove fold rewrites in P-521 scalar multiplication

## Goal

Replace the 16 remaining ADX fold sites in `p521_jscalarmul` with the rule selected by the maintainer and verify that the complete rollout closes the desktop E-core gap while meeting the epic's Lion Cove caller benchmark gate.

## Required

- [Point-operation fold proofs](/quest/m5/speed/p521-shrd-free/point-ops.md) - validate the rule in the point-operation blocks.

## Plan

Extend the checker for calls, loops, conditionals and stack frames. Model, encode and cosimulate `bt`, `not`, `cmovs` and local `call rel32`. Associate each pair of call sites with the same continuation label, and prove that the matching return alone reads the corresponding saved address, including in nested calls. Keep return-slot access addresses equal and normalize any code-address events through the label correspondence. Prove that differences in saved return addresses are confined to private slots, hidden or restored at the block boundary, so the enclosing block retains exact Bisim.

Re-benchmark ECDH, sign, verify and DER verify on desktop E- and P-cores and on nixos. Update ALGORITHMS.md and remove the measured gap once those comparisons meet the goal.
