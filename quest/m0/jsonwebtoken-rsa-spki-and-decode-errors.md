# [S] Accept RSA SPKI in rind-jsonwebtoken JWK export and align decode error classification

## Goal

Fix two behavioral divergences between `rind-jsonwebtoken` and `jsonwebtoken::crypto::aws_lc`:

1. `rsa_pub_components_from_public_key` (`rind-jsonwebtoken/src/lib.rs:266-274`) accepts X.509 `SubjectPublicKeyInfo` DER in addition to PKCS#1 `RSAPublicKey` DER, so `Jwk::from_decoding_key` works on SPKI keys loaded through `DecodingKey::from_rsa_der` just as `decode()` and `jsonwebtoken::crypto::aws_lc` do.
2. Align `decode()` and RSA `encode()` error classification with `jsonwebtoken::crypto::aws_lc` (per `.claude/rules/adapters.md`, which treats adapter divergences as bugs to fix), where `rind-jsonwebtoken`'s eager parsing in `new_signer` / `new_verifier` (`rind-jsonwebtoken/src/lib.rs:66-160`) causes `decode()` with multi-algorithm `Validation.algorithms` (e.g., `[ES256, ES384]`) on a token claiming a different curve to return `ErrorKind::InvalidEcdsaKey` instead of `ErrorKind::InvalidSignature` (and RSA `encode()` on a bad key to return `ErrorKind::InvalidRsaKey` instead of `ErrorKind::Signing`).

Non-goals: weakening strict SPKI ECDSA parsing documented in `rind-jsonwebtoken/README.md`, or removing the `pkcs1` crate dependency before `rind::rsa::PublicKey` exposes component accessors.

## Plan

Decided 2026-12-26 (maintainer): ✅ defer verifier (and RSA signer) key-parse errors to `verify()` / `try_sign()` for `aws_lc` `ErrorKind` parity, updating `malformed_keys_are_errors` in `rind-jsonwebtoken/tests/it/interop.rs` accordingly (rejected: keeping eager `InvalidEcdsaKey`/`InvalidEddsaKey`/`InvalidRsaKey` factory errors and documenting the divergence; splitting into a separate waiting quest).

Root causes:
- `rind-jsonwebtoken/src/lib.rs:266-274` calls only `rsa::PublicKey::from_pkcs1(der)` followed by `pkcs1::RsaPublicKeyRef::from_der(der)`, even though `new_verifier` at line 122 accepts both PKCS#1 and SPKI and upstream `jsonwebtoken-12.0.0/src/crypto/aws_lc/mod.rs:29-34` uses `aws_lc_rs::rsa::PublicKey::from_der` (which accepts both).
- Upstream `jsonwebtoken-12.0.0/src/crypto/aws_lc/{ecdsa.rs:54-60, eddsa.rs:41-47, rsa.rs:87-93}` only checks `decoding_key.family()` in `verifier_factory` and reports key-parse or curve-mismatch errors from `Verifier::verify`, which `verify_signature_body` (`decoding.rs:371-373`) maps to `ErrorKind::InvalidSignature`. Likewise `aws_lc`'s `RsaSigner::new` (`rsa.rs:58-64`) defers parsing to `try_sign`, so `encode()` returns `ErrorKind::Signing(...)` (`errors.rs:186`). Under `rind-jsonwebtoken`, `decode()` propagates `InvalidEcdsaKey` / `InvalidEddsaKey` / `InvalidRsaKey` directly from `verifier_factory` (`decoding.rs:293`), breaking callers that treat `InvalidSignature` as an untrusted token (HTTP 401 or try-next-JWKS-key) and key errors as server misconfiguration.

Implementation steps:
1. In `rind-jsonwebtoken/src/lib.rs:266-274`, update `rsa_pub_components_from_public_key` to parse with `rsa::PublicKey::from_pkcs1(der).or_else(|_| rsa::PublicKey::from_spki(der)).map_err(invalid_rsa)?` and feed `public.as_ref()` (which `rind::rsa::PublicKey` always stores as PKCS#1 DER) into `pkcs1::RsaPublicKeyRef::from_der`.
2. Keep eager parsing for valid keys in `new_verifier` (preserving zero per-verify re-parse cost), update the comment at `rind-jsonwebtoken/src/lib.rs:108`, and wrap any key-parse error in a failing `JwtVerifier` so `verify()` fails and `decode()` returns `ErrorKind::InvalidSignature` matching `aws_lc`. Similarly wrap RSA `new_signer` parse errors in a failing `JwtSigner` so `encode()` returns `ErrorKind::Signing` matching `aws_lc`, while keeping eager `InvalidEcdsaKey`/`InvalidEddsaKey` on ECDSA/EdDSA `new_signer` as `aws_lc` does.
3. Update `malformed_keys_are_errors` (`rind-jsonwebtoken/tests/it/interop.rs:107-153`) so its RSA signer cases and all verifier cases assert that `try_sign()` / `verify()` fails (matching `aws_lc`), and add differential tests against `jsonwebtoken::crypto::aws_lc` covering `Jwk::from_decoding_key` on both PKCS#1 and X.509 SPKI RSA public keys, multi-algorithm `Validation` (`[ES256, ES384]`) with a P-256 key receiving an `ES384`-headed token, malformed RSA/ECDSA/EdDSA `DecodingKey` inputs, and malformed RSA `EncodingKey` inputs.
4. Verify with `just ci`.

## Related

- [Harden rind::rsa key floors, OID separation, component accessors, and OAEP plaintext zeroing](/quest/m4/api-cleanup/rsa-hardening-and-components.md) - will later replace `pkcs1::RsaPublicKeyRef` with `rsa::PublicKey::modulus()` and `exponent()`
