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

The first substantive storage slice is landed in the draft PR. `AesKey128`,
`AesKey192`, and `AesKey256` now store round keys and opaque `AES_KEY` padding
as aligned byte arrays. GHASH, AVX, VAES, and VG tables use aligned byte or
word arrays, with compile-time assertions keeping all x86 key layouts at 256
bytes and keeping `rounds` at offset 240. The two hand models
`VgAesGcmModel.lean` and `VaesKeyModel.lean` are deleted from the proof
registry. `aes_gcm_vaes.rs` and `aes_gcm_vg.rs` have no SIMD intrinsic calls or
`__m128i` storage fields.

Validation for this slice passes the Rust suite, ctgrind, Aeneas extraction,
`admin/prove bytes`, `admin/apple-bytes check`, `admin/ledger check`, and the
full local CI gate. The paired `swole bench origin/main` run measured 98
AES-GCM, AES-CTR, AES-CBC, and QUIC header-protection rows. The final paired
run kept every operation-size row within 3%; the aligned byte schedule now
loads round keys directly at the AES-NI use sites, avoiding a temporary SIMD
schedule in QUIC's short single-block path.

AES-NI, PCLMULQDQ GHASH, and SSE2 bitsliced kernel replacements, their direct
Lean functional and leakage proofs, and the wider operation benchmarks remain
for follow-up PRs.

- [Ground Lean's x86_64 ISA semantics against AeneasVerif/kraken](/quest/m1/foundations/x86-kraken-isa-refinement.md) - grounds the x86_64 Lean ISA semantics for `✓`
- [Split x86_64 AES operations](/quest/m2/split-x86-aes-ops.md) - keeps AES/CTR/GHASH leaves isolated from unrelated Lean rebuilds
- [Port x86_64 AES HOL Light proofs to Lean](/quest/m3/verified/hol-light-to-lean/x86-aes.md) - coordinates x86_64 AES Lean ISA coverage
