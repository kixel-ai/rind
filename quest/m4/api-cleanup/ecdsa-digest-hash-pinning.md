# [M] Enforce hash pinning in ECDSA verify_digest and sign_digest

## Goal

`rind::ecdsa::PublicKey::verify_digest` and `rind::ecdsa::KeyPair::sign_digest` refuse any `Digest` whose hash does not match the key's bound algorithm with `Error::Unsupported`, and `rind::ecdsa::sign` and `rind::ecdsa::verify` expose the missing P-521 cross-hash constants (`P521_SHA256_ASN1`, `P521_SHA256_FIXED`, `P521_SHA384_ASN1`, `P521_SHA384_FIXED`) needed by `rind-aws-lc-rs`. `rind-aws-lc-rs` binds keys to matching `rind::ecdsa` constants directly instead of relying on unpinned digest calls, and all tests and Lean proofs pass.

Non-goals: unbinding the hash or encoding from `ecdsa::KeyPair` / `ecdsa::PublicKey` at load time, or changing `rind::KeyPair::from_pkcs8`.

## Plan

Decided 2026-12-12 (maintainer, `/quest-plan`): ✅ keep bound ECDSA keys, enforce hash pinning in `verify_digest` and `sign_digest`, and add missing P-521 cross-hash constants (rejected: binding ECDSA keys only to their curve and passing scheme at sign/verify; dropping the change).

- In `rind/src/high/signature/ecdsa.rs`, check `digest.id()` against `self.algorithm.hash` in both `PublicKey::verify_digest` and `KeyPair::sign_digest`, returning `Err(Error::Unsupported)` on mismatch (so `sign_digest` also never mixes one SHA-2 hash for the digest with another for RFC 6979 nonces). Update their rustdoc accordingly.
- Add `P521_SHA256_ASN1`, `P521_SHA256_FIXED`, `P521_SHA384_ASN1`, `P521_SHA384_FIXED` to `ecdsa::sign` (and the missing `FIXED` counterparts to `ecdsa::verify`), and verify whether any other `rind-aws-lc-rs` ECDSA verification/signing constants lack a matching `rind::ecdsa` constant (such as `P256_SHA384_*`, `P256_SHA512_*`, `P384_SHA256_*`, `P384_SHA512_*`).
- Update `rind-aws-lc-rs/src/signature.rs` so `EcdsaVerificationAlgorithm::rind` and `rind_signing` map each algorithm to its matching `rind::ecdsa` constant (removing the workaround comment that relied on `verify_digest`/`sign_digest` replacing the hash), and update `rind/tests/crosschecks_curves.rs`, `rind/src/high/signature/tests.rs`, `rind-dimpl`, and `fuzz/fuzzer/sign.rs`.
- Add unit tests confirming that `verify_digest` and `sign_digest` return `Error::Unsupported` when given a SHA-2 digest that differs from the key's bound hash (testing every pair of SHA-256/384/512).
- Update the ECDSA Lean dispatch proofs (`proofs/Rind/{X86_64,Aarch64}/EcdsaDispatch.lean` and related files) and verify with `admin/prove lean`, `admin/ctgrind`, and `just ci`.
- Mark the PR as breaking (`feat!:`) per `STABILITY.md` since rejecting mismatched hashes changes runtime behavior for existing callers.

## Required

- [Remove rind-openmls and the five RustCrypto trait bridges](/quest/m0/slim-down/remove-unused-adapters.md) - avoids churning `rind-signature` before its removal
