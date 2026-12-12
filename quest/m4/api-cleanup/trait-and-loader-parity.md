# [S] Add PartialEq/Eq on algorithm descriptors, .algorithm() accessors, ecdsa::from_scalar, and kem::has_seed

## Goal

All kept `rind` algorithm/suite descriptors implement `PartialEq + Eq` (matching `agreement::Algorithm`), `aead::Key`, `ecdsa::KeyPair`, and `ecdsa::PublicKey` expose `.algorithm()` accessors (matching `hmac::Key`, `agreement`, and `hpke`), `ecdsa::KeyPair::from_scalar` loads a private key from its scalar alone (computing its public key, matching `agreement::PrivateKey::from_scalar` and `ed25519::KeyPair::from_seed`), and `kem::DecapsulationKey::has_seed(&self) -> bool` checks seed presence without copying/wiping the seed (matching `ml_dsa::KeyPair::has_seed`). All additions are non-breaking and preserve dead-code stripping.

Non-goals: removing `ecdsa::KeyPair::from_scalar_and_public_key`, or changing any existing method signatures.

## Plan

Decided 2026-12-12 (maintainer, `/quest-plan`): ✅ add all four non-breaking parity items (`PartialEq`/`Eq` on algorithm descriptors, `.algorithm()` on `aead::Key` and `ecdsa`, `ecdsa::KeyPair::from_scalar`, and `kem::DecapsulationKey::has_seed`) (rejected: adding only `PartialEq`/`Eq` and `.algorithm()`; dropping the change).

- Implement `PartialEq` and `Eq` on every kept algorithm/suite descriptor (comparing by internal ID or value without referencing other algorithms' code, so dead-code stripping is preserved):
  - `aead::Algorithm`, `aead::quic::Algorithm`, `cipher::Algorithm`, `digest::Algorithm`, `hmac::Algorithm`, `hkdf::Algorithm`, `pbkdf2::Algorithm`, `hpke::{Kem, Kdf, Aead, Suite}`, `ecdsa::{SigningAlgorithm, VerificationAlgorithm}`, `rsa::{SigningAlgorithm, VerificationAlgorithm, OaepAlgorithm}`.
  - Note: `rsa::SigningAlgorithm` / `rsa::VerificationAlgorithm` include `const fn` constructors (`pss_sha*`, `floor_in_bytes`), so compare by their semantic fields (`scheme` / `verification` + `min_bits`), not pointer identity.
- Add `.algorithm()` accessors:
  - `aead::Key::algorithm(&self) -> &'static aead::Algorithm` (stored or returned via `Ops` without linking unused ciphers).
  - `ecdsa::PublicKey::algorithm(&self) -> &'static ecdsa::VerificationAlgorithm` and `ecdsa::KeyPair::algorithm(&self) -> &'static ecdsa::SigningAlgorithm` (stored via `ZeroableRef` so `Zeroable` and dead-code stripping stay intact).
- Add `ecdsa::KeyPair::from_scalar(algorithm: &'static SigningAlgorithm, scalar: &[u8]) -> Result<Self, Error>` in `rind/src/high/signature/ecdsa.rs`, computing the uncompressed public key from the validated scalar (constant-time under `admin/ctgrind`, reusing `SigningKey::from_scalar` / `ecdsa::SigningKey`).
- Add `kem::DecapsulationKey::<A>::has_seed(&self) -> bool` in `rind/src/high/kem.rs` (`self.seed.held != 0`), matching `ml_dsa::KeyPair::has_seed`.
- Add unit tests for every added trait impl and method (including `PartialEq` reflexivity/distinction on `rsa::VerificationAlgorithm::floor_in_bytes` and custom PSS salt lengths, `ecdsa::KeyPair::from_scalar` round-trips and ctgrind coverage, `kem::DecapsulationKey::has_seed` for seed-loaded vs expanded ML-KEM keys, and `tests/zeroing.rs`).
- Verify any touched `Ops`/struct layouts in Lean proofs with `admin/prove lean`, `admin/ctgrind`, and `just ci`.

## Required

- [Remove the six unused niche protocols and dead group internals from rind](/quest/m0/slim-down/remove-niche-protocols.md) - scopes descriptor parity cleanly to the kept modules
