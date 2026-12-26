# [S] Accept RFC 4055 RSAES-OAEP-params in RSA SubjectPublicKeyInfo decoding

## Goal

`rind`'s RSA `SubjectPublicKeyInfo` loader (`spki_components` in `rind/src/high/rsa.rs:64-77`) accepts RFC 4055 §4.1 `id-RSAES-OAEP` SPKI keys carrying an `RSAES-OAEP-params` `SEQUENCE` (such as TPM 1.2 Endorsement Key certificates per TCG Credential Profiles V1.2 §3.2.7, which AWS-LC's `evp_asn1.c:53-58` specifically supports) as well as ITU-T X.509 `id-ea-rsa` SPKI keys with `INTEGER` `KeySize` parameters, restoring drop-in parity with `aws-lc-rs` for `rsa::PublicEncryptingKey::from_der`, `rsa::PublicKey::from_der`, and `signature::UnparsedPublicKey`.

All RSA and OAEP Lean proofs and Aeneas extractions pass.

Non-goals: relaxing RSA PKCS#8 private key decoding (`pkcs8_private_components` in `rind/src/high/rsa.rs:552-555`, where AWS-LC's `rsa_priv_decode` requires `NULL` parameters), or changing `id-RSASSA-PSS` enforcement in `rind-aws-lc-rs/src/rsa/pss.rs`.

## Plan

Root cause: `rind/src/high/rsa.rs:27-39` includes `id_RSAES_OAEP` (`1.2.840.113549.1.1.7`) and `id_ea_rsa` (`2.5.8.1.1`) in `key_algorithms!()` to match AWS-LC (`aws-lc/crypto/evp_extra/evp_asn1.c:50-59`). However, `asn1::Any::parse_with_tag` (`rind/src/high/asn1.rs:226-235`) has no `SEQUENCE` (`0x30`) variant and rejects any `SEQUENCE` parameter with `Error::UnexpectedTag`, and `spki_components` (`rind/src/high/rsa.rs:72-76`) rejects every parameter except `None | Some(asn1::Any::Null)`. Per RFC 4055 §4.1, `id-RSAES-OAEP` SPKI parameters are absent or an `RSAES-OAEP-params` `SEQUENCE` (never `NULL`), and AWS-LC's `rsa_pub_decode` (`p_rsa_asn1.c:37-55`) ignores SPKI parameters across all three OIDs.

Implementation steps:
1. Apply the `## Waiting` policy decision in `rind/src/high/asn1.rs` and `rind/src/high/rsa.rs:64-77`:
   - Extend `rind/src/high/asn1.rs` so `AlgorithmIdentifier.parameters` can parse well-formed DER `SEQUENCE` values (keeping all Rust constructs Aeneas-translatable).
   - Update `spki_components` in `rind/src/high/rsa.rs` to permit `RSAES-OAEP-params` `SEQUENCE` on `id-RSAES-OAEP` (and `INTEGER` `KeySize` on `id-ea-rsa`, per the chosen option).
   - Keep `pkcs8_private_components` (`rind/src/high/rsa.rs:552-555`) requiring `NULL` parameters as AWS-LC's `rsa_priv_decode` does.
2. Update rustdoc on `rind/src/high/oaep.rs:181-183` (`EncryptingKey::from_spki`) and `rind/src/high/rsa.rs:60-64`, `docs/migrating/guide.md:379-380`, and `rind-aws-lc-rs/README.md` if parameter rules change.
3. Update existing tests that currently pin the refusal — flip the `id-RSAES-OAEP, default RSAES-OAEP-params` case in `spki_forms_agree` (`rind-tests/tests/crosschecks_rsa.rs:1024-1029`) and remove the `id-RSAES-OAEP` exclusion (value `7`) and its comment at `rind-aws-lc-rs/tests/it/rsa_pss_keys.rs:456-460` — and add unit and differential tests against `aws-lc-rs` covering RFC 4055 `id-RSAES-OAEP` SPKIs (empty `SEQUENCE {}`, SHA-256/384/512 `RSAES-OAEP-params`, absent parameters) and `id-ea-rsa` SPKIs with an `INTEGER` `KeySize` across `rind::rsa::EncryptingKey::from_spki`, `rind_aws_lc_rs::rsa::PublicEncryptingKey::from_der`, and `rind_aws_lc_rs::rsa::PublicKey::from_der`.
4. Re-extract with Aeneas and update RSA / OAEP Lean proofs (`Rsa`, `RsaOaepLoad`, `Der/Keys`) on Linux; verify with `just prove lean --changed` and `just ci`.

## Hosts

- linux - Lean proof checking and Aeneas extraction run on Linux

## Waiting

- Maintainer: How strictly should `spki_components` validate parameters on `id-RSAES-OAEP` and `id-ea-rsa` SPKIs?
  - Accept any well-formed DER `SEQUENCE` (or absent) on `id-RSAES-OAEP` and optional `INTEGER`/`NULL`/absent on `id-ea-rsa`, while keeping `rsaEncryption` restricted to `NULL` or absent (Recommended) - accepts RFC 4055 OAEP keys (such as TPM 1.2 EK certs) and X.509 `id-ea-rsa` keys without adding a full OAEP-params parser to proven ASN.1 code, while still rejecting bogus parameter tags on `rsaEncryption`
  - Parse and enforce RFC 4055 `RSAES-OAEP-params` (`hashAlgorithm`, `maskGenAlgorithm`, `pSourceAlgorithm`) against `EncryptingKey`'s `OaepAlgorithm` - catches algorithm/key parameter mismatches, at the cost of diverging from AWS-LC's `rsa_pub_decode` (which ignores parameters) and expanding ASN.1 and Lean proof surface
  - Ignore SPKI parameters for all three RSA OIDs like AWS-LC `rsa_pub_decode` - exact `aws-lc-rs` parity with minimal code, at the cost of accepting arbitrary DER parameters on `rsaEncryption` SPKIs (relaxing the strictness documented in `rind-aws-lc-rs/README.md`)

## Related

- [Harden rind::rsa key floors, OID separation, component accessors, and OAEP plaintext zeroing](/quest/m4/api-cleanup/rsa-hardening-and-components.md) - splits `id-RSAES-OAEP` off `rind::rsa::{KeyPair, PublicKey}` while keeping permissive loading for `rind-aws-lc-rs` under `rind::rsa::legacy`
