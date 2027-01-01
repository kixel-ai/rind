# [S] Pin Zeroable enum/Option layouts and fix symmetric AEAD consistency gaps

## Goal

Close `#[repr(Rust)]` layout-soundness gaps under `unsafe impl Zeroable` and fix minor symmetric AEAD edge-case inconsistencies in `rind`:

1. **`#[repr(Rust)]` layouts under `unsafe impl Zeroable` and unchecked slice `zeroise`:**
   - `rind/src/low/x86_64/ghash.rs:25,91` (`GhashTable`, which contains niche-bearing fields and `Drop`-implementing variants `Ssse3`/`Nohw`), `rind/src/low/x86_64/aes.rs` (`HwKey`, `HwDecKey`), and `rind/src/low/aarch64/aes.rs` (`HwKey`, `HwDecKey`) omit `#[repr(u8)]` while relying on discriminant `0` mapping to the first variant.
   - `rind/src/aead.rs:631,666` (`NonceCounter { next: Option<u64>, .. }`) and `rind/src/mid/mldsa.rs:247,502` (`KeyPair<P> { seed: Option<[u8; SEED_LEN]>, .. }`) rely on `#[repr(Rust)] Option<T>` assigning tag `0` to `None` (contrast `rind/src/mid/mlkem.rs:881-885`, which avoids `Option` for this reason).
   - `rind/src/low/generic/zeroise.rs:9-13` (`zeroise<T: Zeroable>(&mut [T])`) omits the compile-time `const { ManuallyDrop::new(MaybeUninit::<T>::zeroed().assume_init()) }` check that `zeroise_value` performs at lines 16-25.
   - `rind/src/high/signature/ml_dsa.rs:177-180` (`KeyPair<P>`) lacks the compile-time `unpadded!` assertion used by `high::kem::DecapsulationKey<A>`.
2. **Symmetric AEAD consistency:**
   - Use `key.ctr_from_secret` in `rind/src/mid/gcm_sealer.rs:275-289` (`masked_tag`) when `iv.len() != 12` (consistent with `message_ctr` so the secret-derived counter never relies on `VG_MIN_BLOCKS > 1`).
   - Check lengths before drawing OS randomness in `rind/src/aead.rs:747-756` (`RandomizedNonceKey::seal_in_place_separate_tag`) and before deriving the HChaCha20 subkey in `rind/src/mid/xchacha20poly1305.rs:97-135`, and zero unexposed tail bytes of `aead::gcm::Tag` on the 96-bit IV truncated-tag path (`rind/src/aead/gcm.rs:139-162`).

Non-goals: rewriting `hpke::{Sender, Recipient, Exporter}` drop glue, deleting `low/generic/hide.rs`, or changing public API signatures.

## Plan

Decided 2026-12-31 (Orchestrator, `/quest-plan` bug-hunt audit): ✅ bundle the `Zeroable` layout/const-check fixes and `masked_tag` / AEAD pre-check consistency fixes into one `[S]` `m0` quest (rejected: folding unrelated HPKE drop-pass or `hide.rs` cleanups into this quest).

Implementation steps:

1. **Pin `Zeroable` layouts and add compile-time checks:**
   - Add `#[repr(u8)]` to `x86_64::ghash::GhashTable`, `x86_64::aes::{HwKey, HwDecKey}`, and `aarch64::aes::{HwKey, HwDecKey}`.
   - Replace `Option<u64>` in `aead::NonceCounter` and `Option<[u8; SEED_LEN]>` in `mid::mldsa::KeyPair<P>` with explicit layout-pinned types (`#[repr(u8)]` enum with `None = 0` or `(bool, T)` matching `mid::mlkem.rs`), and add the `unpadded!` const-assert on `high::signature::ml_dsa::KeyPair<P>`.
   - Add the `const { ManuallyDrop::new(unsafe { MaybeUninit::<T>::zeroed().assume_init() }) };` check to `low::generic::zeroise::zeroise` (`zeroise.rs:9-13`).
   - If changing `NonceCounter` or `mid::mldsa::KeyPair` shifts release drop glue, run `just prove drop-listings` and `just prove lean --changed`.
2. **Fix symmetric AEAD consistency items:**
   - Call `key.ctr_from_secret` in `gcm_sealer::masked_tag` (`gcm_sealer.rs:275-289`) when `iv.len() != 12`.
   - Move `check_lengths` ahead of `SystemRandom.fill` in `RandomizedNonceKey::seal_in_place_separate_tag` (`aead.rs:747-756`) and ahead of `subkey` in `XChaCha20Poly1305` (`xchacha20poly1305.rs:97-135`).
   - Zero `tag.bytes[tag.len..]` on the 96-bit IV truncated-tag path in `aead::gcm::Key::seal_in_place_separate_tag` (`aead/gcm.rs:139-162`).
   - Add targeted unit tests for each fix (plus `AesCtrStream` / `ChaCha20Stream` partial final-block draining and `AesKek<_, Kwp>` CT coverage).
3. **Verify:**
   - Run `just test aes chacha20poly1305 mldsa`, `just prove lean --changed`, `admin/ctgrind`, Miri (portable), and `just ci`.

## Hosts

- linux - runs Lean proof checks, `drop-listings`, `admin/ctgrind`, and `just ci`
