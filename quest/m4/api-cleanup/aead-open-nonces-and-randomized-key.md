# [M] Drop assume_unique_for_key on AEAD open, finish RandomizedNonceKey, and mark Sealer must_use

## Goal

`aead::Key::open_in_place` and `aead::Key::open_in_place_separate_tag` accept `&[u8; 12]` instead of `Nonce`, `aead::gcm::Key::open_in_place` and `open_in_place_separate_tag` accept `&[u8]` instead of `Iv<'_>` (still validating non-empty / `< 2^61` bytes with `Error::WrongLength`), `aead::RandomizedNonceKey` implements `Clone`, `seal_in_place_separate_tag`, `open_in_place_separate_tag`, and `hkdf::KeyType` derivation (with `RandomNonce` implementing `TryFrom<&[u8]>`), and `aead::Sealer` carries `#[must_use]`. All adapters, tests, docs, and Lean proofs pass.

Non-goals: changing `aead::Key`'s sealing `Nonce` or `gcm::Key`'s sealing `Iv<'_>` uniqueness wrappers, changing `aad: &[u8]` to vectored AAD (owned by [aead-vectored-aad](/quest/m4/api-cleanup/aead-vectored-aad.md)), or changing `Sealer`'s cipher linking (owned by [sealer-links-one-cipher](/quest/m4/adoption/sealer-links-one-cipher.md)).

## Plan

Decided 2026-12-12 (maintainer, `/quest-plan`): ✅ take `&[u8; 12]` on `aead::Key::open_*` (and `&[u8]` on `gcm::Key::open_*`), finish `RandomizedNonceKey`, and mark `Sealer` `#[must_use]` (rejected: keeping `Nonce`/`Iv` on `open_*`; dropping the change).

- In `rind/src/aead.rs`:
  - Change `Key::open_in_place` and `Key::open_in_place_separate_tag` to take `nonce: &[u8; 12]` so `Nonce::assume_unique_for_key` is reserved strictly for sealing (where reuse breaks confidentiality and authenticity). Update rustdoc examples so they no longer wrap decryption nonces in `assume_unique_for_key`.
  - Add `#[must_use = "call finish() to produce the authentication tag"]` on `Sealer`.
  - On `RandomizedNonceKey`: derive/implement `Clone` (under `Entry::new_secret()`, matching `aead::Key::clone`), add `seal_in_place_separate_tag` and `open_in_place_separate_tag`, and accept `&[u8; 24]` or `RandomNonce` consistently on open (keeping `RandomNonce` with `TryFrom<&[u8]>` returning `Error::WrongLength`, matching `Tag`).
  - Support `RandomizedNonceKey` derivation through `hkdf::KeyType` (either in this PR or coordinated with [hkdf-infallible-and-no-okm](/quest/m4/api-cleanup/hkdf-infallible-and-no-okm.md) via a marker/algorithm type).
- In `rind/src/aead/gcm.rs`:
  - Change `gcm::Key::open_in_place` and `open_in_place_separate_tag` to take `iv: &[u8]` and run `check_gcm_iv(iv)?` internally, keeping `Iv::assume_unique_for_key` for sealing only.
- Update callers across the workspace (`rind/src/high/hpke.rs`, `rind-rustls`, `rind-ring`, `rind-aws-lc-rs`, `rind-dimpl`, `rind-str0m`, `rind-bench`, `fuzz`, `rind/tests/`, `MIGRATING.md`).
- Update Lean proofs (`proofs/Rind/{X86_64,Aarch64,Armv7}/GcmKey.lean`, `AeadDispatch.lean`, `XChaCha20Poly1305.lean`, and related files), add tests for `RandomizedNonceKey` clone/separate-tag/zeroing/ctgrind and `RandomNonce::try_from`, and verify with `admin/prove lean`, `admin/ctgrind`, and `just ci`.
- Mark the PR as breaking (`feat!:`) per `STABILITY.md`.

## Required

- [Remove rind-openmls and the five RustCrypto trait bridges](/quest/m0/slim-down/remove-unused-adapters.md) - avoids churning `rind-aead` and `rind-openmls` before their removal
