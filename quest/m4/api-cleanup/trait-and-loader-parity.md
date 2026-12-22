# [S] Add PartialEq/Eq on algorithm descriptors and .algorithm() accessors

## Goal

All kept `rind` algorithm and suite descriptors implement `PartialEq + Eq` (matching `agreement::Algorithm`), and `aead::Key`, `ecdsa::KeyPair`, and `ecdsa::PublicKey` expose `.algorithm()` accessors (matching `hmac::Key`, `agreement`, and `hpke`). All additions are non-breaking and preserve per-algorithm dead-code stripping.

Non-goals: adding `ecdsa::KeyPair::from_scalar` or `kem::DecapsulationKey::has_seed` (dropped: no workspace caller needs them, and `kem::DecapsulationKey` has no `to_pkcs8()` so serializers already branch on `to_seed()`), or changing any existing method signatures.

## Plan

Decided 2026-12-12 (maintainer, `/quest-plan` + review): ✅ add `PartialEq`/`Eq` on kept algorithm descriptors and `.algorithm()` on `aead::Key`, `ecdsa::KeyPair`, and `ecdsa::PublicKey`, and drop `ecdsa::KeyPair::from_scalar` and `kem::DecapsulationKey::has_seed` (rejected: adding `from_scalar` and `has_seed`; dropping all parity items).

The descriptor comparisons and three accessors are implemented. RSA descriptors compare by their parameters, including the verification floor and PSS salt length. The ECDSA keys use `ZeroableRef` so wiping a key does not leave an invalid reference.

Remaining validation on the integrated tree:

- Check the AEAD and ECDSA dispatch bindings and the release drop traces on x86-64 and AArch64 with `admin/prove lean`. Confirm the descriptor field and payload offsets still match the zeroing tests.
- Run `admin/ctgrind` on the descriptor and accessor tests and `just ci` against the PR base. Confirm that the AEAD accessor preserves per-algorithm dead-code stripping.
