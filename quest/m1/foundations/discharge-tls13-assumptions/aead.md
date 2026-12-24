# [S] Discharge open assumptions on x86_64 AES-GCM theorems

## Goal

Every pinned theorem behind x86_64's TLS 1.3 AES-GCM rows in `benchmarks/verified.toml` (`aes128-gcm/*`, `aes128-gcm-open/*`, `aes256-gcm/*`, `aes256-gcm-open/*`, `aes128-gcm-sealer/*`, `aes256-gcm-sealer/*`) leaves no open assumption, without loosening the checker.

Non-goals: retiring hand models (tracked in [thin-rust-hand-models](/quest/m1/foundations/thin-rust-hand-models.md) and [simd-to-asm](/quest/m1/foundations/simd-to-asm/README.md)).

## Plan

Decided 2026-12-21 (maintainer, `/quest-import`, [kixel-ai/rind#2512](https://github.com/kixel-ai/rind/issues/2512)): ✅ keep [#2494](https://github.com/kixel-ai/rind/pull/2494)'s checker strict: compose closed theorems in Lean, pin constructor theorems, and reduce CPU checks to reviewed `ENVIRONMENT` checks (rejected: loosening the Python checker).

`RunsVaesAesGcm` (`proofs/Rind/X86_64/AesGcmVaes.lean`) was the last open assumption, on `aes_gcm_new` and `aes_gcm_sealer`, and through `aes_gcm_new` on the seals' and opens' `KeyReady`. It now states only the entry guard and CPU checks that `ENVIRONMENT` lists. `HaveVaesAvx2ForAesGcm::avx_movbe` is a quote-checked model and Aeneas translates `LazyVgKey` over `LazyBox`'s unsigned contract, so Lean proves the rest. What remains is to check that in Lean and refresh the verdicts.

If the checker still leaves `RunsAesGcm` open, pin a theorem per tier that proves it, as `RunsCipher.linux`, `.avx2` and `.no_ssse3` (`proofs/Rind/X86_64/ChaCha20Cipher.lean`) do for ChaCha20's entries.

Verify with `admin/prove lean --changed`, refresh `benchmarks/lean-proofs.json` [as its rules say](/CONTRIBUTING.md#benchmark-proof-marks) and `docs/benchmarks.md`, and run `admin/test-lean-dependencies`, `admin/bench-report-test` and `just ci`.

## Hosts

- linux - `admin/prove lean` runs on Linux (`azure-x64` or `azure-arm`)

## Related

- [Replace x86_64 Rust AES, CBC, CTR, AES-GCM, and GHASH intrinsics with assembly](/quest/m1/foundations/simd-to-asm/x86-aes-gcm.md) - owns these proofs' code and also isolates `LazyVgKey`
- [Thin non-SIMD LLM-written Rust hand-models and fuzz remaining models against Rust](/quest/m1/foundations/thin-rust-hand-models.md) - retires the non-SIMD hand models these theorems reach
