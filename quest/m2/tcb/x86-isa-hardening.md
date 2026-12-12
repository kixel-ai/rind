# [L] Exercise x86_64 ISA models on directed inputs

## Goal

In `admin/prove vg`, check VG's and rind's x86_64 straight-line instructions on fixed edge cases alongside random cases on the CPU or Intel SDE. Record the check and its limits in the instruction-model ledger.

## Plan

Decided 2026-12-12 (maintainer, /quest-run): Replace the per-class generators with one seed-independent family of start images shared by `insnCase` and `extCase`. Cross every pair of boundary values in every pair of GPRs with all 16 CF/ZF/SF/OF inputs. Include zero, all-ones and lane patterns in vector registers, empty, single-bit and full opmasks, and unaligned and window-edge memory placements. Use the existing encodings, without synthetic aliasing, exhaustive masking modes or per-instruction coverage reports. Bound the image count for the 90-minute job and the stream size. Count and skip model faults without retrying directed cases, keep at least one runnable case per block, and try unaligned addresses even on alignment-requiring forms. Split the HOL Light comparison into [a flag-definedness check](/quest/m2/tcb/x86-flag-definedness.md).

## Related

- [Ground RindIsa AArch64 instruction semantics against Arm ASL via sail-lean](/quest/m2/tcb/sail-lean-aarch64.md) - sibling AArch64 ISA grounding quest
- [pyca/verified-garbage's proofs are vendored and checked by rind](/quest/m1/vg-proofs/README.md) - checks VG's proofs over these ISA models
