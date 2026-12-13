# [L] SHA-1 is proven on x86_64 with AVX2 and without SHA-NI

## Goal

`sha1_avx2` in `low/x86_64/sha1.rs` is proven against FIPS 180-4, discharging `Sha1Routine`'s `Avx2` case.

## Plan

- Restructure `sha1_avx2` for Aeneas: its closures, `&mut` swaps, `as_chunks`, and raw stores. Gate the restructuring on a benchmark of the AVX2-without-SHA-NI tier: keep it only within noise of the current code.
- Route: Aeneas, with the AVX2 intrinsics it uses modelled in `Rind/X86_64/Simd.lean` from verified-garbage's cosimulated TCB functions.

## Required

- [SHA-1 on x86_64 with the SHA extensions](/quest/m3/verified/sha1/x86-shani.md) - lands first, per the decided order
