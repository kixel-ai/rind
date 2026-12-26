# [M] Replace production black_box CT barriers and unbarriered secret masks with low::ct::opaque

## Goal

Replace every remaining non-test production `core::hint::black_box` constant-time barrier (`mid/aes_cbc.rs`, `mid/aes_kw.rs`, `low/generic/ct_copy.rs`, `mid/p384.rs`) and unbarriered secret-mask idiom (`mid/aes_cbc.rs::ct_mask_lt`, `mid/aes_kw.rs`, `mid/p256.rs::booth_recode_w7`, `low/generic/ghash_nohw.rs::NohwTable::new`, `low/x86_64/ghash.rs::shift_key`, `low/x86_64/ghash_ssse3_x86_64.rs::times_x`, `low/arm/poly1305_arm.rs::freeze`) with `low::ct::opaque` (zero-instruction register-tied inline assembly), add a unit test preventing new production `black_box` uses outside `low/ct.rs` and `low/generic/hide.rs`, and delete the then-unreachable `core.hint.black_box` model from `proofs/Rind/Core.lean`.

Non-goals: touching `low/ct.rs`, `low/generic/hide.rs`, `cpuid.rs`, or AArch64 DIT (already handled in [kixel-ai/rind#2786](https://github.com/kixel-ai/rind/pull/2786)), replacing 64-bit `overflowing_add`/`overflowing_sub` carry chains in `low/generic/bignum.rs` or `low/generic/poly1305.rs` (intentionally using single-register hardware carry flags, with hidden chain outputs already verified under `ctgrind`/`ct-qemu`), or adding `Entry::new_secret()` to sub-block streaming hash buffering (`Blockwise::update` / `Sponge::absorb`).

## Plan

Culprit PRs:
- [kixel-ai/rind#381](https://github.com/kixel-ai/rind/pull/381), [kixel-ai/rind#612](https://github.com/kixel-ai/rind/pull/612), and [kixel-ai/rind#1822](https://github.com/kixel-ai/rind/pull/1822) used `core::hint::black_box` (documented in `rind/src/low/ct.rs` as best-effort and memory-backed) as a constant-time barrier in `mid/aes_cbc.rs`, `mid/aes_kw.rs`, `low/generic/ct_copy.rs`, and `mid/p384.rs`, and left `aes_cbc::ct_mask_lt` and `aes_kw`'s `past` mask unbarriered.
- [kixel-ai/rind#178](https://github.com/kixel-ai/rind/pull/178), [kixel-ai/rind#172](https://github.com/kixel-ai/rind/pull/172), [kixel-ai/rind#1822](https://github.com/kixel-ai/rind/pull/1822), and [kixel-ai/rind#2620](https://github.com/kixel-ai/rind/pull/2620) guarded `gcm_mul64_wide`'s bit masks in `low/generic/ghash_nohw.rs` with `low::ct::opaque` while leaving the key-dependent GHASH reduction masks in `low/generic/ghash_nohw.rs::NohwTable::new`, `low/x86_64/ghash.rs::shift_key`, and `low/x86_64/ghash_ssse3_x86_64.rs::times_x` unbarriered.
- [kixel-ai/rind#706](https://github.com/kixel-ai/rind/pull/706) left `mid/p256.rs::booth_recode_w7` without a barrier on `sign` (whereas `mid/p521.rs::booth_recode_w5` already wraps `sign` in `low::ct::opaque`), and [kixel-ai/rind#106](https://github.com/kixel-ai/rind/pull/106) left `low/arm/poly1305_arm.rs::freeze`'s `swap = 0u32.wrapping_sub(y4 >> 26)` unbarriered.

Decided 2026-12-25 (maintainer delegated via `/quest-plan`): ✅ standardize all production CT barriers and remaining unbarriered secret masks onto `low::ct::opaque`, enforce the ban on production `black_box` mechanically in `rind/src/low/tests.rs`, and delete the resulting dead `Rind.Core:core.hint.black_box` model (rejected: keeping `black_box` in those four files; touching `bignum.rs`/`poly1305.rs` 64-bit carry chains; coupling this quest to [kixel-ai/rind#2786](https://github.com/kixel-ai/rind/pull/2786)).

Implementation steps:

1. **Replace production `black_box` barriers and guard unbarriered secret masks:**
   - `rind/src/mid/aes_cbc.rs`: replace `black_box(last[15])` and `black_box(bad)` with `low::ct::opaque(...)`, and wrap `ct_mask_lt`'s returned `u8` mask in `low::ct::opaque(...)`.
   - `rind/src/mid/aes_kw.rs`: replace `black_box` on `claimed`, `bad`, and `past & u64::from(key[i])` with `low::ct::opaque(...)`, and wrap `past` in `low::ct::opaque(...)`.
   - `rind/src/low/generic/ct_copy.rs`: replace `black_box(cond)` in `ct_copy` and `black_box(bit as i32)` in `ct_select_i16` with `low::ct::opaque(...)`, and wrap each derived `mask` (`u8` / `u16`) in `low::ct::opaque(...)` so LLVM cannot recover the `{0, !0}` mask pattern and emit a branch on cmov-less targets.
   - `rind/src/mid/p384.rs` and `rind/src/mid/p256.rs`: replace `core::hint::black_box` in `p384::booth_recode_w5` and wrap `sign` in `p256::booth_recode_w7` with `low::ct::opaque(...)` (matching `mid/p521.rs::booth_recode_w5`).
   - `rind/src/low/generic/ghash_nohw.rs`: wrap `carry = low::ct::opaque(0u64.wrapping_sub(hi >> 63))` in `NohwTable::new` (matching `gcm_mul64_wide` in the same file).
   - `rind/src/low/x86_64/ghash.rs` and `rind/src/low/x86_64/ghash_ssse3_x86_64.rs`: hide `shift_key`'s 128-bit reduction mask via `low::ct::opaque(0u64.wrapping_sub((h >> 127) as u64))` expanded to `u128` (without modifying `low/ct.rs`), and wrap `0u64.wrapping_sub(hi & 1)` in `times_x` with `low::ct::opaque(...)`.
   - `rind/src/low/arm/poly1305_arm.rs`: wrap `swap = low::ct::opaque(0u32.wrapping_sub(y4 >> 26))` in `freeze`.
2. **Enforce mechanically (`rind/src/low/tests.rs`):**
   - Add a unit test alongside `no_debug_assert_beside_unsafe` scanning non-test production Rust code under `rind/src/` (excluding `#[cfg(test)]` modules/files, `rind/src/test/`, `rind/src/low/ct.rs`, `rind/src/low/generic/hide.rs`, `rind/src/low/ct_{binsec,qemu}.rs`, `rind/src/low/x86_64/ct_sde.rs`, and `rind/src/low/vartime_planted.rs`) and failing if any production line references `black_box`.
3. **Update Lean translations/proofs and delete dead `core.hint.black_box` model:**
   - Re-extract affected modules with Aeneas and update the mechanical `simp only [low.ct.opaque, ...]` rewrites in `proofs/Rind/X86_64/{AesModesApi,AesKw,MlKemKem,MlKemCoding,P256Base,P384Keygen,GhashFold,Ghash,GhashSsse3Table}.lean` (and corresponding `Aarch64`, `Armv7`, `Portable`, and `Mcu` proofs, including `freeze_spec` in `proofs/Rind/Armv7/Poly1305Bytes.lean`). Every target's `FunsExternal.lean` already defines `low.ct.opaque_u32` and `low.ct.opaque_u64` as identity, so zero new axioms or `HUMAN_REVIEWED_FOUNDATIONS` entries are introduced.
   - Refresh the compiled object-code proofs of `ct_copy::<32>` and `from_message_bits` in `proofs/Rind/Rust/{Arm,X86}.lean` if switching `ct_copy.rs` from `black_box` to `low::ct::opaque` changes their emitted machine instructions, and verify with `admin/prove bytes`.
   - Once `core.hint.black_box` has zero translated callers, delete `core.hint.black_box` from `proofs/Rind/Core.lean`, `proofs/Rind/SpecTest/Core.lean`, `admin/spec-tests/src/core_models.rs`, and `admin/foundation-sources.toml`.
4. **Validation:**
   - Run `just prove lean --changed`, `admin/prove bytes`, `admin/spec-tests/check-core-models`, `admin/ctgrind`, `admin/ct-binsec`, `admin/ct-qemu`, and `just ci`.

## Hosts

- linux - Aeneas extraction, Lean proof checking, `admin/ctgrind`, `admin/ct-binsec`, and `admin/ct-qemu` run on Linux (`azure-x64` or `azure-arm`)

## Related

- [Trim unused and avoidable stdlib hand-models from Rind/Core.lean](/quest/m1/foundations/trim-core-hand-models.md) - companion TCB shrink of `Rind/Core.lean`; this quest additionally retires `core.hint.black_box` once its four production callers switch to `low::ct::opaque`
