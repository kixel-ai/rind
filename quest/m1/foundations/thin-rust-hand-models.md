# [L] Thin non-trivial LLM-written Rust hand-models and fuzz remaining models against Rust

## Goal

Eliminate or shrink the ~30k lines of non-trivial LLM-written Rust hand-models listed in `admin/lean_foundations.py` (such as `AesGcmModel.lean`, `AesNohwModel.lean`, `AesNohwCbcModel.lean`, `GcmStreamModel.lean`, `KemModel.lean`, `XWingModel.lean`, `Sha256x8Model.lean`, `Sha256x4Model.lean`, and `ChaCha20NeonModel.lean`) by isolating untranslatable lines into tiny `#[inline(always)]` Rust helpers so Aeneas translates the surrounding logic, and differentially fuzz every remaining executable hand-model against compiled Rust.

## Plan

Decided 2026-12-16 (maintainer, `/quest-plan`): ✅ non-trivial LLM-written Rust hand-models and SIMD intrinsic models force `?` until thinned/eliminated or audited, while trivial quote-checked Aeneas dispatch shims stay documented on `/foundations` (rejected: allowing large hand-models under `✓`; blocking `✓` on trivial dispatch shims).

- Tackle the largest hand-models first (starting with `X86_64/AesGcmModel.lean` at ~1,880 lines, `X86_64/KemModel.lean` at ~1,146 lines, `X86_64/XWingModel.lean`, `Rind/GcmStreamModel.lean`, and the `AesNohw*` / `Sha256x*` / `ChaCha20Neon` models).
- For each file, refactor the Rust (measuring benchmarks to stay within `AGENTS.md`'s 3% speed budget) or split out the few lines using raw pointers, `transmute`, `as_chunks`, or `zip` into tiny `#[inline(always)]` helpers so Aeneas translates 90%+ of the function automatically.
- Replace Rind's hand-written SIMD/NEON intrinsic models (`X86_64/Simd.lean`, `Aarch64/Neon.lean`) where covered by `microsoft/SymCrypt`'s `feature/verifiedcrypto` Lean intrinsic axioms (`SymCRust/lean/Intrinsics/Axioms/{X86_64,Aarch64}/` covering SSE2, SSSE3, AVX2, AES-NI, PCLMULQDQ/GHASH, and AArch64 NEON/AES).
- Remove each retired hand-model from `admin/lean_foundations.py`, `admin/prove`'s `check_quote` list, and `proofs/README.md`.
- Extend `admin/spec-tests` / `admin/spec-fuzz` so every remaining executable hand-model (including `Core.lean` and SIMD/NEON intrinsic models) is differentially fuzzed directly against compiled Rust on random and boundary inputs, not just text-quote checked.

## Related

- [Every hand model of untranslated Rust is retired](/quest/m2/verified/aeneas-fn-pointers.md) - tracks the upstream Aeneas issues that retire the remaining trivial dispatch shims
- [Quarantine Rind's proof foundations under proofs/Foundations/](/quest/m1/foundations/quarantine-layout.md) - quarantines any remaining models under `proofs/Foundations/RustModels/`
