# [L] SHA-1 is proven on x86_64 with the SHA extensions

## Goal

`low/x86_64/sha1.rs`'s SHA-NI routines, `sha1_compress_blocks_shaext` and `sha1_compress_padded_shaext` with its finish pad, are proven against FIPS 180-4, discharging `Sha1Routine`'s `Shaext` case.

## Plan

- Route: Aeneas, modelling `sha1rnds4`, `sha1nexte`, `sha1msg1`, and `sha1msg2` from verified-garbage's cosimulated TCB functions (adding `sha1msg1` and `sha1nexte` there, with cosimulation, if still missing), beside `Rind/X86_64/Simd.lean`'s existing intrinsic models.
- Prove the padded entry against the padding statement `Sha1Blocks` now assumes.

## Required

- [x86_64 SHA-1 per-path contract](/quest/m3/verified/sha1/x86-routine.md) - defines the dispatch cases this proof discharges
