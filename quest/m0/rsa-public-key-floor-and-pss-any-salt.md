# [S] Enforce 2048-bit floor on rsa::PublicKey and move PSS_*_ANY_SALT to verify::legacy

## Goal

Close the two remaining permissive RSA verification defaults left outside [rsa-key-floors-and-oid-separation](/quest/m4/api-cleanup/rsa-key-floors-and-oid-separation.md) so weak moduli and 0-byte-salt PSS verification cannot enter through `rind::rsa`'s default surface:

- Enforce `>= 2048` bits at construction in `rsa::PublicKey::{from_pkcs1, from_spki, from_components}` (unifying the 2048-bit floor across all four main RSA key types: `KeyPair`, `PublicKey`, `DecryptingKey`, and `EncryptingKey`). Today `rsa::PublicKey` silently loads 1017-bit keys (`MIN_PUBLIC_MODULUS_BITS = 1017`, a `ring` compatibility floor), so callers who parse, pin, or validate peer keys via `rsa::PublicKey::from_spki` receive a weak key without error unless they manually check `modulus_bits() >= 2048`.
- Move `< 2048`-bit RSA public-key loading (1017..=8192 bits) into `rind::rsa::legacy::{public_key_from_pkcs1, public_key_from_spki, public_key_from_components}` for strict upstream parity in `rind-ring` (`RSA_PKCS1_1024_8192_*` and `floor_in_bytes`) and `rind-aws-lc-rs` (`PublicEngine` 1024..=8192 bits). Zero other adapters (`rind-rustls`, `rind-dimpl`, `rind-jsonwebtoken`, `rind-rcgen`, `rind-object-store`) load sub-2048-bit RSA keys.
- Move `PSS_SHA256_ANY_SALT`, `PSS_SHA384_ANY_SALT`, and `PSS_SHA512_ANY_SALT` from `rind::rsa::verify` into `rind::rsa::verify::legacy`. Those constants accept 0-byte PSS salts (weakening PSS's randomized security guarantee compared to TLS 1.3 / FIPS 186-5 / JWS's hash-length salt) and have zero adapter callers (`rind-rustls`, `rind-ring`, and `rind-aws-lc-rs` all use fixed hash-length `PSS_SHA*` or explicit `PssSaltLength`).

All workspace callers, adapters, tests, `docs/migrating/guide.md`, and RSA Lean proofs pass.

Non-goals: bloating [rsa-key-floors-and-oid-separation](/quest/m4/api-cleanup/rsa-key-floors-and-oid-separation.md), removing 1024-bit legacy RSA verification from `rind::rsa::verify::legacy` or weakening `rind-ring` / `rind-aws-lc-rs` parity, or introducing a separate `LegacyPublicKey` struct duplicating `PublicKey`'s DER/component machinery.

## Plan

Decided 2026-12-29 (afk, /quest-afk):
- ✅ Enforce `>= 2048` bits in `rsa::PublicKey::{from_pkcs1, from_spki, from_components}` and place 1017..=8192-bit loaders in `rind::rsa::legacy` (matching how `rsa-key-floors-and-oid-separation` quarantines 2047-bit `KeyPair` loading) — closes the 1017-bit public-key loading gap across all four main RSA key types while avoiding a duplicate `LegacyPublicKey` type and keeping `mid::rsa_pub::RsaPublicKey` / `KeyOk` intact for legacy verification (rejected: leaving `rsa::PublicKey` at 1017 bits; creating a separate `rsa::legacy::LegacyPublicKey` struct that duplicates `WaitOnce` DER encoding, component accessors, and Lean proofs).
- ✅ Move `PSS_SHA{256,384,512}_ANY_SALT` from `rsa::verify` to `rsa::verify::legacy` — verified zero adapter callers across the workspace, keeping main `rsa::verify` strictly on standard fixed-salt schemes while preserving `ANY_SALT` under `verify::legacy` for callers that need OpenSSL `RSA_PSS_SALTLEN_AUTO` compatibility (rejected: deleting `ANY_SALT` outright; leaving it in main `rsa::verify`).

Amended 2026-12-31 (maintainer, `/quest-plan` release-readiness audit): ✅ promote from `m4/api-cleanup/` into `m0` as a `rind` `0.6.0` release blocker (holding `0.6.0` for the remaining monomorphic/RSA breaking API wave, waiting on claimed [PR #3171](https://github.com/kixel-ai/rind/pull/3171) in `m4` rather than moving claimed `rsa-key-floors-and-oid-separation.md`).

Implementation steps:

1. **Enforce 2048-bit floor on `rsa::PublicKey` and move `PSS_*_ANY_SALT` (`rind/src/high/signature/rsa.rs`, `rind/src/lib.rs`):**
   - In `rsa::PublicKey::{from_pkcs1, from_spki, from_components}`, check `key.modulus_len_bits() >= MIN_BITS` (2048), returning `KeyFormatError::RsaModulus` below 2048 bits (matching `EncryptingKey::checked` in `rind/src/high/oaep.rs`).
   - Add `rind::rsa::legacy::{public_key_from_pkcs1, public_key_from_spki, public_key_from_components}` calling `PublicKey::from_key` without the 2048-bit check (accepting 1017..=8192 bits, while still enforcing `rsa::KeyPair`/`PublicKey`'s `id-RSAES-OAEP` OID policy from `rsa-key-floors-and-oid-separation` or sharing `rind-aws-lc-rs`'s permissive SPKI loader as needed).
   - Move `PSS_SHA256_ANY_SALT`, `PSS_SHA384_ANY_SALT`, and `PSS_SHA512_ANY_SALT` from `rsa::verify` into `rsa::verify::legacy`, and update `rind/src/lib.rs` re-exports and rustdoc.
2. **Update adapters, tests, docs, and Lean proofs:**
   - Update `rind-ring/src/rsa.rs` and `rind-aws-lc-rs/src/rsa/engine.rs` to load public keys via `rind::rsa::legacy::public_key_from_*` (preserving exact 1024..=8192 / `floor_in_bytes` upstream parity).
   - Update `rind/src/high/signature/tests.rs`, `rind-tests/tests/crosschecks_rsa.rs`, `rind-tests/`, `fuzz/`, and `docs/migrating/guide.md`, adding unit tests confirming `rsa::PublicKey::{from_pkcs1, from_spki, from_components}` reject 1024-bit and 2047-bit keys with `KeyFormatError::RsaModulus` while `rsa::legacy::public_key_from_*` still loads them for `verify::legacy::PKCS1_1024_*`.
   - Re-extract with Aeneas and update RSA public-key load / panic-freedom Lean proofs across x86_64, aarch64, and portable (plus armv7 if still present when this lands); verify with `just prove lean --changed`, `admin/ctgrind`, `admin/adapter-api`, and `just ci`.
   - Mark the PR as breaking (`feat!:`) per `docs/stability.md`.

## Hosts

- linux - Aeneas extraction, Lean proof checking, and `admin/ctgrind` run on Linux (`azure-x64` or `azure-arm`)

## Waiting

- kixel-ai/rind: [PR #3171](https://github.com/kixel-ai/rind/pull/3171) ([rsa-key-floors-and-oid-separation](/quest/m4/api-cleanup/rsa-key-floors-and-oid-separation.md)) lands on `main`, introducing `rind::rsa::legacy` and enforcing `>= 2048` bits on `rsa::KeyPair`. Check with `gh pr view 3171 --repo kixel-ai/rind --json state`.

## Related

- [Harden rind::rsa 2048-bit key floors and id-RSAES-OAEP OID separation](/quest/m4/api-cleanup/rsa-key-floors-and-oid-separation.md) - introduces `rind::rsa::legacy` and enforces `>= 2048` bits on `rsa::KeyPair`
- [Clean up rind's pre-1.0 public API for safety, footprint, and consistency](/quest/m4/api-cleanup/README.md) - coordinates pre-1.0 API breaking changes
- [Verify rind's pre-1.0 public API surface end-to-end](/quest/m0/verify-pre-1-0-api.md) - closing `0.6.0` API verification sweep waiting on this quest
