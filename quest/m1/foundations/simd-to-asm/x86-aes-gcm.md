# [XL] Replace x86_64 Rust AES, AES-GCM, GHASH, and bitsliced SSE2 intrinsics with assembly

## Goal

`rind/src/low/x86_64/{aes,aes_gcm,ghash}.rs`, `rind/src/low/generic/aes_nohw.rs` (SSE2 bitsliced path), and the `__m128i` key/table wrappers in `rind/src/low/x86_64/aes_gcm_{avx,vaes,vg}.rs` use no `core::arch` SIMD intrinsics or `__m128i` struct fields: every SIMD kernel runs assembly checked by `admin/prove bytes` and `admin/apple-bytes` with Lean functional and leakage proofs, Aeneas translates the Rust key/dispatch wrappers cleanly over aligned `[u8; 16]` / `[u64; 2]` arrays, and `proofs/Rind/X86_64/{AesGcmModel,AesNohwModel,AesNohwCbcModel,VgAesGcmModel,VaesKeyModel}.lean` are retired from `admin/lean_foundations.py` (with zero remaining `Simd.lean` or `AesGcmModel` imports) within `AGENTS.md`'s 3% speed budget.

## Plan

Decided 2026-12-18 (maintainer, `/quest-plan`): ✅ prefer audited upstream assembly (`Vale`, `aws-lc`, `s2n-bignum`) within the 3% speed budget, write minimal new `global_asm!` / `.s` routines only for gaps, and land in parallel with `x86-kraken-isa-refinement` (rejected: keeping Rust intrinsics with SymCrypt axioms; Lean-generator-only emission; gating on ISA grounding first).

- Replace `__m128i` round-key and GHASH-table fields across `aes.rs`, `aes_gcm.rs`, `ghash.rs`, `aes_gcm_avx.rs`, `aes_gcm_vaes.rs`, and `aes_gcm_vg.rs` with aligned `[u8; 16]` / `[u64; 2]` arrays so Aeneas translates the key setup and wrapper boundaries cleanly and `X86_64/{VgAesGcmModel,VaesKeyModel}.lean` retire with zero `Simd.lean` or `AesGcmModel` dependency.
- Audit each x86_64 SIMD AES/GHASH tier against upstream assembly (`Vale` AVX/MOVBE, `aws-lc` AES-NI/VAES/vpaes/GHASH, in-tree VG routines): adopt audited upstream routines wherever they stay within 3% at every dispatched size, and write minimal `global_asm!` routines (SysV + Win64 ABI via `admin/parse-asm` / `rind-asm`) for the remaining AES-NI key expansion, single-block/CTR/by-8/short GCM, PCLMULQDQ GHASH, and SSE2 bitsliced `aes_nohw` (AES, CTR, CBC) gaps.
- Prove functional correctness (against Vale's FIPS 197 and `Rind.GhashSpec`) and leakage contracts for every newly added routine in Lean on the shared x86_64 ISA layer (binding cleanly into `Kraken` grounding as it lands), and wire `admin/prove bytes`, `admin/apple-bytes`, `admin/ctgrind`, `admin/ct-sde`, and `admin/ct-vartime`.
- Delete `proofs/Rind/X86_64/{AesGcmModel,AesNohwModel,AesNohwCbcModel,VgAesGcmModel,VaesKeyModel}.lean` and remove them from `admin/lean_foundations.py`, `admin/prove`, and `proofs/README.md`.
- Run paired `swole` benchmarks across AES-GCM, AES-CTR, AES-CBC, and QUIC header protection on all x86_64 tiers to confirm no >3% regression.

### Progress

AES round keys and GHASH tables now use aligned byte or word arrays. Aeneas
translates the VAES key setup and accessors, and `VaesKey.lean` proves them
directly. `VaesKeyModel.lean` is retired. The two assembly calls and the
table views used by the remaining loop models are isolated in the
quote-checked, unaudited `VaesInitBinding.lean`.

The AES-NI, PCLMULQDQ GHASH, and SSE2 bitsliced kernels still need assembly,
proofs, and benchmarks; sequence hot TLS 1.3 AES-NI and PCLMULQDQ GHASH slices
ahead of the cold fallback SSE2 bitsliced `aes_nohw` path, and bind remaining
kernels via `SysV` `CallDesc` ([generic-abi-descriptor](/quest/m1/foundations/generic-abi-descriptor.md))
with `#check_spec_boundary` entry and output satisfiability witnesses
([abi-axiom-satisfiability](/quest/m1/foundations/abi-axiom-satisfiability.md))
rather than adding more bespoke `*Binding.lean` files. Isolate the atomic cache
in `LazyVgKey` (coordinating with [discharge-tls13-assumptions/aead](/quest/m1/foundations/discharge-tls13-assumptions/aead.md))
to retire `VgAesGcmModel.lean` along with the remaining intrinsic models.

## Related

- [Ground Lean's x86_64 ISA semantics against AeneasVerif/kraken](/quest/m1/foundations/x86-kraken-isa-refinement.md) - grounds the x86_64 Lean ISA semantics for `✓`
- [Port x86_64 AES HOL Light proofs to Lean](/quest/m3/verified/hol-light-to-lean/x86-aes.md) - coordinates x86_64 AES Lean ISA coverage
- [Replace bespoke ABI bindings with one generic calling-convention descriptor per architecture](/quest/m1/foundations/generic-abi-descriptor.md) - replaces `VaesInitBinding.lean` and supplies `SysV` `CallDesc` for remaining slices
- [Prove every *Linked ABI constructor satisfiable and fix copyrow bounds](/quest/m1/foundations/abi-axiom-satisfiability.md) - enforces entry and output satisfiability witnesses
- [Discharge open assumptions on AES-GCM and ChaCha20-Poly1305 theorems](/quest/m1/foundations/discharge-tls13-assumptions/aead.md) - coordinates `LazyVgKey` isolation
