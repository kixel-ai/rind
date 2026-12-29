# [M] Type HPKE encapsulated keys, add detached-tag HPKE methods, and enforce #[must_use] on signatures and secrets

## Goal

Close the remaining misuse gaps in `rind::hpke` and across non-`Result` cryptographic output types in `rind`:

- Keep HPKE's RFC 9180 runtime-negotiated `Suite` descriptors, while replacing raw `enc: &[u8]` in `hpke::Recipient::new` and `hpke::Exporter::recipient` with `&hpke::EncapsulatedKey`, adding `EncapsulatedKey::from_bytes(kem: &'static Kem, bytes: &[u8]) -> Result<Self, Error>` so malformed or mismatched-KEM encapsulated keys are rejected at the type boundary.
- Add `hpke::Sender::seal_in_place_separate_tag` and `hpke::Recipient::open_in_place_separate_tag` (matching `aead::Key`), and verify that `in_out.extend` grew `in_out.as_mut()` by `TAG_LEN` before committing the sequence number in `hpke::Sender::seal_in_place_append_tag`.
- Mark every non-`Result` security-critical output type and producer with `#[must_use]`: `ed25519::Signature`, `ed25519::KeyPair::sign`, `ecdsa::Signature`, `rsa::Signature`, `kem::DecapsulationKey::decapsulate`, `kem::SharedSecret`, `agreement::SharedSecret`, and `hpke::EncapsulatedKey` (coordinating `aead::Tag`/`Sealer::finish` in [monomorphic-aead](/quest/m1/foundations/monomorphic-aead.md), `digest::Digest` in [monomorphic-digest](/quest/m1/foundations/monomorphic-digest.md), and `hmac::Tag` in [monomorphic-hmac-hkdf-pbkdf2](/quest/m1/foundations/monomorphic-hmac-hkdf-pbkdf2.md)).

All workspace callers, adapters, tests, `docs/migrating/guide.md`, and HPKE Lean proofs pass.

Non-goals: replacing HPKE's runtime-negotiated `Suite` / `Kem` / `Kdf` / `Aead` descriptors with compile-time generics (TLS ECH negotiates HPKE suites at runtime).

## Plan

Decided 2026-12-25 (maintainer, `/quest-plan`): ✅ keep `hpke` runtime-negotiated while typing `EncapsulatedKey` + adding separate-tag methods and `#[must_use]` across non-`Result` signature/secret producers (rejected: monomorphizing HPKE suites; leaving `Recipient::new` taking raw `&[u8]`).

- **Typed `hpke::EncapsulatedKey` (`rind/src/high/hpke.rs`):**
  - Add `EncapsulatedKey::from_bytes(kem: &'static Kem, bytes: &[u8]) -> Result<Self, Error>` validating length and encoding (documenting RFC 9180 uncompressed points vs compressed/hybrid handling for `aws-lc-rs` / `rustls` parity) and storing the KEM descriptor alongside the bytes so passing an `EncapsulatedKey` for the wrong KEM to `Recipient::new` / `Exporter::recipient` fails with `Error::Unsupported`.
  - Change `Recipient::new(suite, private_key, enc: &EncapsulatedKey, info)` and `Exporter::recipient(kdf, private_key, enc: &EncapsulatedKey, info)` to take `&EncapsulatedKey`.
- **HPKE separate-tag & safe `InOut` room check:**
  - Add `Sender::seal_in_place_separate_tag(&mut self, aad: &[u8], in_out: &mut [u8]) -> Result<aead::Tag, Error>` and `Recipient::open_in_place_separate_tag<'a>(&mut self, aad: &[u8], tag: aead::Tag, in_out: &'a mut [u8]) -> Result<&'a mut [u8], Error>`.
  - In `Sender::seal_in_place_append_tag`, reserve and verify `TAG_LEN` bytes via `in_out.extend(&[0u8; TAG_LEN])` + `checked_sub(old_len) == Some(TAG_LEN)` *before* sealing or advancing `self.sealing.seq`, so a non-growing custom `InOut` buffer fails cleanly without encrypting or burning a sequence number.
- **`#[must_use]` sweep across `rind`:**
  - Add `#[must_use]` to `ed25519::Signature`, `ed25519::KeyPair::sign`, `ecdsa::Signature`, `rsa::Signature`, `kem::DecapsulationKey::decapsulate`, `kem::SharedSecret`, `agreement::SharedSecret`, and `hpke::EncapsulatedKey` (plus `ml_dsa::Signature`).
- **Update callers, docs, and Lean proofs:**
  - Update `rind-rustls/src/hpke.rs`, `rind-aws-lc-rs`, `rind-bench`, `fuzz`, `rind-tests`, and `docs/migrating/guide.md`.
  - Update HPKE Lean proofs (`Hpke`, `HpkeSetup`, `HpkeConstructors`) and verify with `just prove lean --changed`, `admin/ctgrind`, and `just ci`.
  - Mark the PR as breaking (`feat!:`) per `docs/stability.md`.

## Hosts

- linux - Lean proof checking and Aeneas extraction run on Linux (`azure-x64` or `azure-arm`)

## Related

- [Monomorphic typed AEAD API, open nonces, vectored AAD, and RandomizedNonceKey](/quest/m1/foundations/monomorphic-aead.md) - adds `#[must_use]` on `aead::Tag`/`gcm::Tag`/`Sealer::finish` and `InOut` checks on `aead::*::seal_in_place_append_tag`
- [Monomorphic typed digest API and non-consuming fork_finish](/quest/m1/foundations/monomorphic-digest.md) - adds `#[must_use]` on `digest::Digest<H>`
- [Monomorphic typed HMAC, HKDF, and PBKDF2 APIs](/quest/m1/foundations/monomorphic-hmac-hkdf-pbkdf2.md) - adds `#[must_use]` on `hmac::Tag<H>`
- [Monomorphic typed agreement API with cached parsed public keys](/quest/m4/api-cleanup/monomorphic-agreement.md) - sibling monomorphic curve-agreement cleanup in `agreement`
