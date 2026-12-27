# [S] Complete adapter public-key drop zeroing, zeroing canaries, and SECP384R1MLKEM1024 test parity

## Goal

Close every remaining adapter key-zeroing leak and zeroing-test blind spot left after [#3002](https://github.com/kixel-ai/rind/pull/3002), [#2933](https://github.com/kixel-ai/rind/pull/2933), [#3016](https://github.com/kixel-ai/rind/pull/3016), and [#2967](https://github.com/kixel-ai/rind/pull/2967):

- Every copied public key in `rind-aws-lc-rs` and `rind-ring` wipes its whole value on drop — including `PrivateDecryptingKey`'s embedded PKCS#1 public key DER, rejected `rsa::KeyPair::new` error paths, and cloned/standalone `PublicKey` values (matching both `AGENTS.md` and upstream `aws-lc-rs 1.20.0`'s `Drop for PublicKey`).
- `rind-ring`'s `PublicKey::wipe` uses volatile `zeroize` on `self.len` rather than a dead-store-eliminable `self.len = 0`.
- All 8 adapters' `detects_a_leak` zeroing canaries use `std::hint::black_box`, and `rind-rustls` tests `SECP384R1MLKEM1024` zeroing while using `MlKem1024::{ENCAPS_LEN, CIPHERTEXT_LEN}` constants.

Non-goals: re-doing the CT/platform doc sync already landed in [#3002](https://github.com/kixel-ai/rind/pull/3002), or changing `rind`'s own drop-glue proofs.

## Plan

Follows up on [#3002](https://github.com/kixel-ai/rind/pull/3002) (which finished the CT/platform doc sync and first-pass `KeyPair::drop` wiping from the superseded `quest/m2/adapter-zeroing-and-ct-doc-sync.md`) and [#2967](https://github.com/kixel-ai/rind/pull/2967) (which landed `SECP384R1MLKEM1024` from the deleted `quest/m0/rustls-secp384r1-mlkem1024.md`).

Implementation steps:
1. **Move `Drop` wiping onto the copied public-key types (`rind-aws-lc-rs`, `rind-ring`):**
   - `rind-aws-lc-rs/src/rsa.rs:248-257,1022-1029,1096-1105`: wipe `PublicKey`'s `der`, `n`, `e` and `EncryptingInner`'s `der` in their own `Drop` impls (or via `Wiped<...>`), which simultaneously fixes `PrivateDecryptingKey` direct-drop leaks, `rsa::KeyPair::new` rejection-path leaks (`rsa.rs:80-87`), and cloned `PublicKey` leaks while matching upstream `aws-lc-rs 1.20.0/src/rsa/key.rs:465-472`.
   - `rind-aws-lc-rs/src/signature.rs:1010-1014,1256`: implement `Drop` wiping on `EcdsaPublicKey` (`point`, `spki`) and `Ed25519PublicKey`.
   - `rind-ring/src/rsa.rs:64-92,182-186`: implement `Drop` wiping on `rsa::PublicKey` (closing both `KeyPair::new` error-path leaks and cloned `PublicKey` leaks).
   - `rind-ring/src/signature.rs:158-161`: replace `self.len = 0;` with `zeroize::Zeroize::zeroize(&mut self.len);`.
   - Extend `rind-aws-lc-rs/tests/zeroing.rs` and `rind-ring/tests/zeroing.rs` to assert wiping of `PrivateDecryptingKey`'s PKCS#1 public DER, rejected `rsa::KeyPair::new` keys, and cloned `PublicKey`s.
2. **Finish `black_box` leak canaries and `SECP384R1MLKEM1024` cleanup:**
   - Add `std::hint::black_box(...)` to `detects_a_leak` in `rind-aws-lc-rs/tests/zeroing.rs:41-45`, `rind-ring/tests/zeroing.rs:31-35`, and `rind-rcgen/tests/zeroing.rs:48-52` (matching the 5 adapters `#3016` updated).
   - Add `SECP384R1MLKEM1024` to `hybrid_exchange` in `rind-rustls/tests/zeroing.rs:51,59`, and replace hardcoded `1568` at `rind-rustls/src/kx_group.rs:66-67` with `mlkem::MlKem1024::{ENCAPS_LEN, CIPHERTEXT_LEN}` (matching `MlKem768` at lines 42–43, 54–55).
   - Check whether `TlsRecordSealingKey::seal_out_of_place_append` (`aead/tls.rs:148-153`, `aead.rs:891-918`) should validate `self.check(...)` after `try_reserve` and before copying plaintext into `out`, matching `aws-lc-rs 1.20.0`. (Do not wrap `seal_in_place_scatter`'s temporary `joined` buffer in `Wiped<Vec<u8>>`: `AGENTS.md` forbids wiping plaintexts, and `joined` holds ciphertext on drop.)
3. **Validation:**
   - Run `just ci` (`rs`, `rs-extended`, `audit`, `adapters`, `semver`) and confirm every adapter's `tests/zeroing.rs` passes in both debug and `test-fast`/release profiles.

## Related

- [Zero output buffers on error in rind-aws-lc-rs LessSafeKey AEAD methods](/quest/m0/aws-lc-rs-aead-error-zeroing.md) - sibling `rind-aws-lc-rs` error-zeroing work (including over-long `LessSafeKey::open` parity)
- [Consolidate adapter test support into an unpublished rind-test-support crate](/quest/m4/consolidate-test-support-crate.md) - deduplicates `freed/` zeroing helpers across adapters
