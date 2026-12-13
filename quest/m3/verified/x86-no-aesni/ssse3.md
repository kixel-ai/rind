# [XL] Prove x86_64's SSSE3 vpaes and GHASH assembly

## Goal

Prove the [AES APIs](/quest/m3/verified/x86-no-aesni/README.md) on SSSE3
CPUs without the full hardware feature set. Use disjoint benchmark rows
`["ssse3", "!aes"]`, `["ssse3", "aes", "!pclmulqdq"]` and
`["ssse3", "aes", "pclmulqdq", "!sse4.1"]`.

## Plan

- On `RindIsa.X86_64` prove aws-lc's six vpaes entries, ten helpers with
  their private register conventions, and `gcm_ghash_ssse3`. Give each a
  functional and a VG-style leakage contract. Prove the key schedules,
  FIPS 197 rounds, CTR, CBC and GHASH including the constants and table
  layout. Translate and prove Rust's `Ssse3Table::new` with Aeneas and use
  the shared dispatch, padding and composed GCM proofs.
- Reuse VG's `pshufb`, `palignr`, `pandn`, `paddd` and SSE shifts and
  rind's call, RIP-relative and indexed addressing models. Extend encoding
  and semantics for missing forms such as `movhlps`, cosimulating additions
  in `Cosim/RindX86_64.lean`. Check `VPAES_CONSTS` loads, LEAs, indexed
  reads and call relocations against the emitted objects. Register all 17
  functions including the helpers in `RindIsa/Proven.lean`.
- Give vpaes routines with internal `.p2align 4` dedicated Mach-O text
  sections through `vpaes_routine!`, following `aes_cbc.rs`. Check
  `admin/apple-bytes check` and the Linux bytes and relocations. Retire
  dedicated constant-time harnesses only where the remaining checks cover
  all surrounding Rust and key setup under the 2026-11-18 ruling.

## Required

- [SSE2 AES](/quest/m3/verified/x86-no-aesni/sse2.md) - the shared AES dispatch and composed GCM proofs
