# [L] SHA-1 is proven on aarch64 with the crypto extension

## Goal

`low/aarch64/sha1.rs`, rind's intrinsics, is proven against FIPS 180-4's SHA-1 block function, retiring the aarch64 `ShaBlocks` SHA-1 case for CPUs with the crypto extension.

## Plan

- Route: Aeneas. Model `sha1c`, `sha1p`, `sha1m`, `sha1h`, `sha1su0`, and `sha1su1` from verified-garbage's cosimulated TCB functions (see the [epic](/quest/m3/verified/sha1/README.md)).
- Reuse `Rind/Portable/Sha1Compress.lean`'s round, window, and fold lemmas, four rounds per instruction.

## Required

- [x86_64 SHA-1 per-path contract](/quest/m3/verified/sha1/x86-routine.md) - lands first, per the decided order
