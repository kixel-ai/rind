# [XL] Replace x86_64 Rust AES, AES-GCM, GHASH, and bitsliced SSE2 intrinsics with assembly

## Goal

`rind/src/low/x86_64/{aes,aes_gcm,ghash}.rs`, `rind/src/low/generic/aes_nohw.rs` (SSE2 bitsliced path), and the `__m128i` key/table wrappers in `rind/src/low/x86_64/aes_gcm_{avx,vaes,vg}.rs` use no `core::arch` SIMD intrinsics or `__m128i` struct fields: every SIMD kernel runs assembly checked by `admin/prove bytes` and `admin/apple-bytes` with Lean functional and leakage proofs, Aeneas translates the Rust key/dispatch wrappers cleanly over aligned `[u8; 16]` / `[u64; 2]` arrays, and `proofs/Rind/X86_64/{AesGcmModel,AesNohwModel,AesNohwCbcModel,VgAesGcmModel,VaesKeyModel}.lean` are retired from `admin/lean_foundations.py` (with zero remaining `Simd.lean` or `AesGcmModel` imports) within `AGENTS.md`'s 3% speed budget.

## Plan

### Progress

This slice migrates AES round-key and GHASH-table storage to aligned byte
arrays and retires `VgAesGcmModel.lean` and `VaesKeyModel.lean`. AES-NI,
PCLMULQDQ GHASH, and SSE2 bitsliced kernel replacements remain for follow-up
PRs.

Decided 2026-12-18 (maintainer, `/quest-plan`): ✅ prefer audited upstream assembly (`Vale`, `aws-lc`, `s2n-bignum`) within the 3% speed budget, write minimal new `global_asm!` / `.s` routines only for gaps, and land in parallel with `x86-kraken-isa-refinement` (rejected: keeping Rust intrinsics with SymCrypt axioms; Lean-generator-only emission; gating on ISA grounding first).

- Replace `__m128i` round-key and GHASH-table fields across `aes.rs`, `aes_gcm.rs`, `ghash.rs`, `aes_gcm_avx.rs`, `aes_gcm_vaes.rs`, and `aes_gcm_vg.rs` with aligned `[u8; 16]` / `[u64; 2]` arrays so Aeneas translates the key setup and wrapper boundaries cleanly and `X86_64/{VgAesGcmModel,VaesKeyModel}.lean` retire with zero `Simd.lean` or `AesGcmModel` dependency.
- Audit each x86_64 SIMD AES/GHASH tier against upstream assembly (`Vale` AVX/MOVBE, `aws-lc` AES-NI/VAES/vpaes/GHASH, in-tree VG routines): adopt audited upstream routines wherever they stay within 3% at every dispatched size, and write minimal `global_asm!` routines (SysV + Win64 ABI via `admin/parse-asm` / `rind-asm`) for the remaining AES-NI key expansion, single-block/CTR/by-8/short GCM, PCLMULQDQ GHASH, and SSE2 bitsliced `aes_nohw` (AES, CTR, CBC) gaps.
- Prove functional correctness (against Vale's FIPS 197 and `Rind.GhashSpec`) and leakage contracts for every newly added routine in Lean on the shared x86_64 ISA layer (binding cleanly into `Kraken` grounding as it lands), and wire `admin/prove bytes`, `admin/apple-bytes`, `admin/ctgrind`, `admin/ct-sde`, and `admin/ct-vartime`.
- Delete `proofs/Rind/X86_64/{AesGcmModel,AesNohwModel,AesNohwCbcModel,VgAesGcmModel,VaesKeyModel}.lean` and remove them from `admin/lean_foundations.py`, `admin/prove`, and `proofs/README.md`.
- Run paired `swole` benchmarks across AES-GCM, AES-CTR, AES-CBC, and QUIC header protection on all x86_64 tiers to confirm no >3% regression.

The first ABI-preserving slice is landed in the draft PR. `AesKey128` and
`AesKey192` now store their opaque `AES_KEY` padding as byte arrays, with
compile-time assertions keeping all three x86 key layouts at 256 bytes and
keeping `rounds` at offset 240. Round-key SIMD fields, kernels, generated
wrappers, proofs, and dispatch behavior are unchanged in this slice.

Validation for the slice passes focused Rust tests, ctgrind, Aeneas extraction
and the touched Lean build, `admin/prove bytes`, `admin/apple-bytes check`, and
paired AES-GCM `swole` benchmarks. The benchmark measured all 57 rind AES-GCM
seal/open and key rows against `main`, with every change within noise and below
the 3% budget.

Remaining work is the substantive migration. It includes the round-key and
GHASH table arrays, assembly replacements for the AES/GHASH and bitsliced
kernels, generator and ABI updates, Lean functional and leakage proofs,
retiring the SIMD model modules, and the wider operation benchmarks and
cross-platform validation described above.

- [Ground Lean's x86_64 ISA semantics against AeneasVerif/kraken](/quest/m1/foundations/x86-kraken-isa-refinement.md) - grounds the x86_64 Lean ISA semantics for `✓`
- [Split x86_64 AES operations](/quest/m2/split-x86-aes-ops.md) - keeps AES/CTR/GHASH leaves isolated from unrelated Lean rebuilds
- [Port x86_64 AES HOL Light proofs to Lean](/quest/m3/verified/hol-light-to-lean/x86-aes.md) - coordinates x86_64 AES Lean ISA coverage
