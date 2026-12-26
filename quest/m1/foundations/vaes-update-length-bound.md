# [S] Tighten VaesUpdate.lean axiom length bounds to match proved theorems

## Goal

Tighten `hbig` in `proofs/Rind/X86_64/VaesUpdate.lean`'s `avx2_update_spec` and `avx512_update_spec` from `bulk.length < 2 ^ 64` to `bulk.length < 2 ^ 63` (discharged internally from the existing AES-GCM caller length bounds `inout.length ≤ 2 ^ 36 - 32` and `inout.length < 2 ^ 61`, leaving every public API theorem statement and `benchmarks/verified.toml` unchanged), eliminating the soundness over-claim where the raw axioms assert conclusions for `bulk.length ∈ [2^64 - 256, 2^64 - 1]` beyond what `AesGcmAvx2Update.lean` (`len + 192 ≤ 2 ^ 64`) and `AesGcmAvx512Update.lean` (`len + 256 ≤ 2 ^ 64`) actually prove.

Non-goals: weakening or altering any public API theorem statement (`aes_gcm_encrypt_vaes`, `aes_gcm_decrypt_vaes`, `VaesReady.tagged`, `AesGcmSealSpec`, `AesGcmOpenSpec`, or HPKE), migrating `VaesUpdate.lean` off raw axioms onto `SysV` `CallDesc` (tracked in `/quest/m1/foundations/unify-ffi-axioms.md`), or retiring `AesGcmModel.lean` (tracked in `/quest/m1/foundations/simd-to-asm/x86-aes-gcm.md`).

## Plan

Culprit PR: [kixel-ai/rind#1525](https://github.com/kixel-ai/rind/pull/1525) introduced `avx2_update_spec` and `avx512_update_spec` with `hbig : bulk.length < 2 ^ 64`, while the proved kernel theorems require `len + 192 ≤ 2 ^ 64` (`AesGcmAvx2Update.lean` `Call.tableOff`) and `len + 256 ≤ 2 ^ 64` (`AesGcmAvx512Update.lean` `Call.len_lt`). Aeneas's `Slice` invariant only guarantees `length ≤ Usize.max` (`< 2 ^ 64`), so `bulk.length < 2 ^ 63` must be discharged from the stricter GCM length bounds already present at the VAES call sites rather than added to public theorem signatures.

Decided 2026-12-24 (maintainer, `/quest-plan`): ✅ tighten `hbig` immediately in a standalone PR rather than leaving the over-claim open until `unify-ffi-axioms.md` migrates `VaesUpdate` onto `CallDesc` (rejected: deferring the fix to `unify-ffi-axioms.md`).

Implementation steps:
1. **Tighten both axioms and discharge internally from existing GCM bounds**:
   - Change `hbig : bulk.length < 2 ^ 64` to `hbig : bulk.length < 2 ^ 63` in both `avx2_update_spec` and `avx512_update_spec` in `proofs/Rind/X86_64/VaesUpdate.lean`, updating their docstrings to cite `len + 192 ≤ 2 ^ 64` / `len + 256 ≤ 2 ^ 64`.
   - Add `(hbig : inout.length < 2 ^ 63)` to internal helper theorems `avx2_bulk` and `avx512_bulk` (and carry the already-checked `inout.length ≤ 2 ^ 36 - 32` bound into the `hbulk` callback argument of internal helpers `aes_gcm_{encrypt,decrypt}_avx{2,512}` and `aes_gcm_{seal,open_separate_tag}_avx{2,512}_of_bulk`).
   - Discharge `hbig` in `proofs/Rind/X86_64/VaesApi.lean` from `inout.length ≤ 2 ^ 36 - 32` in `aes_gcm_encrypt_vaes` / `aes_gcm_decrypt_vaes` (already established in the non-`WrongLength` branch) and from `hin : inout.length < 2 ^ 61` in `VaesReady.tagged`, keeping every public API theorem statement, HPKE theorem, and `benchmarks/verified.toml` entry completely unchanged.
2. **Validation**:
   - Run `just prove lean --changed`, `admin/ledger check`, and `just ci`.

## Hosts

- linux - Lean proof checking runs on Linux (`azure-x64` or `azure-arm`)

## Related

- [Share closed ABI axioms by calling convention and assembly family](/quest/m1/foundations/unify-ffi-axioms.md) - eventually retires `VaesUpdate.lean`'s raw axioms onto `SysV` `CallDesc`
- [Replace x86_64 Rust AES, AES-GCM, and GHASH intrinsics with assembly](/quest/m1/foundations/simd-to-asm/x86-aes-gcm.md) - retires `AesGcmModel.lean` around `VaesKernel.update`
