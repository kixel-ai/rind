# [S] Accept RFC 4055 RSAES-OAEP-params in RSA SubjectPublicKeyInfo decoding

## Goal

`rind`'s RSA `SubjectPublicKeyInfo` loader (`spki_components` in `rind/src/high/rsa.rs:64-77`) accepts RFC 4055 §4.1 `id-RSAES-OAEP` SPKI keys carrying a well-formed DER `SEQUENCE` (such as `RSAES-OAEP-params` in TPM 1.2 Endorsement Key certificates per TCG Credential Profiles V1.2 §3.2.7, which AWS-LC's `evp_asn1.c:53-58` specifically supports) in addition to existing `NULL`/absent parameters, and ITU-T X.509 `id-ea-rsa` SPKI keys carrying an optional `INTEGER` `KeySize` (or `NULL`/absent), while keeping `rsaEncryption` restricted to `NULL` or absent. This restores drop-in parity with `aws-lc-rs` for `rsa::PublicEncryptingKey::from_der`, `rsa::PublicKey::from_der`, and `signature::UnparsedPublicKey`.

All RSA and OAEP Lean proofs and Aeneas extractions pass.

Non-goals: parsing or enforcing semantic `RSAES-OAEP-params` fields against `OaepAlgorithm` (AWS-LC's `rsa_pub_decode` ignores SPKI parameters, and semantic parsing expands proven ASN.1 surface), relaxing `rsaEncryption` SPKI parameters beyond `NULL`/absent, relaxing RSA PKCS#8 private key decoding (`pkcs8_private_components` in `rind/src/high/rsa.rs:552-555`, where AWS-LC's `rsa_priv_decode` requires `NULL` parameters), or changing `id-RSASSA-PSS` enforcement in `rind-aws-lc-rs/src/rsa/pss.rs`.

## Plan

Decided 2026-12-26 (W8-P7 adversarial audit): ✅ accept any well-formed DER `SEQUENCE` (preserving existing `NULL` and absent acceptance for `aws-lc-rs` parity and `rind-tests/tests/crosschecks_rsa.rs:1017`) on `id-RSAES-OAEP` and optional `INTEGER`/`NULL`/absent on `id-ea-rsa`, while keeping `rsaEncryption` restricted to `NULL` or absent (rejected: parsing and enforcing RFC 4055 `RSAES-OAEP-params`, which diverges from AWS-LC's `rsa_pub_decode` and bloats proven ASN.1/Lean proofs; ignoring SPKI parameters across all three OIDs, which relaxes `rsaEncryption` strictness documented in `rind-aws-lc-rs/README.md`).

Root cause: `rind/src/high/rsa.rs:27-39` includes `id_RSAES_OAEP` (`1.2.840.113549.1.1.7`) and `id_ea_rsa` (`2.5.8.1.1`) in `key_algorithms!()` to match AWS-LC (`aws-lc/crypto/evp_extra/evp_asn1.c:50-59`). However, `asn1::Any::parse_with_tag` (`rind/src/high/asn1.rs:226-235`) has no `SEQUENCE` (`0x30`) variant and rejects any `SEQUENCE` parameter with `Error::UnexpectedTag`, and `spki_components` (`rind/src/high/rsa.rs:72-76`) rejects every parameter except `None | Some(asn1::Any::Null)`. Per RFC 4055 §4.1, `id-RSAES-OAEP` SPKI parameters are absent or an `RSAES-OAEP-params` `SEQUENCE` (never `NULL`), and AWS-LC's `rsa_pub_decode` (`p_rsa_asn1.c:37-55`) ignores SPKI parameters across all three OIDs.

Implementation steps:
1. Update `rind/src/high/asn1.rs` and `rind/src/high/rsa.rs:64-77`:
   - Extend `rind/src/high/asn1.rs` so `AlgorithmIdentifier.parameters` can parse well-formed DER `SEQUENCE` values (keeping all Rust constructs Aeneas-translatable).
   - Update `spki_components` in `rind/src/high/rsa.rs` to permit `None | Some(asn1::Any::Null(_) | asn1::Any::Sequence(_))` on `id-RSAES-OAEP`, `None | Some(asn1::Any::Null(_) | asn1::Any::Integer(_))` on `id-ea-rsa`, and `None | Some(asn1::Any::Null(_))` on `rsaEncryption`.
   - Keep `pkcs8_private_components` (`rind/src/high/rsa.rs:552-555`) requiring `NULL` parameters as AWS-LC's `rsa_priv_decode` does.
2. Update rustdoc on `rind/src/high/oaep.rs:181-183` (`EncryptingKey::from_spki`) and `rind/src/high/rsa.rs:60-64`, `docs/migrating/guide.md:379-380`, and `rind-aws-lc-rs/README.md` to state the per-OID parameter rules.
3. Update existing tests that currently pin the refusal — flip the `id-RSAES-OAEP, default RSAES-OAEP-params` case in `spki_forms_agree` (`rind-tests/tests/crosschecks_rsa.rs:1024-1029`) and remove the `id-RSAES-OAEP` exclusion (value `7`) and its comment at `rind-aws-lc-rs/tests/it/rsa_pss_keys.rs:456-460` — and add unit and differential tests against `aws-lc-rs` covering RFC 4055 `id-RSAES-OAEP` SPKIs (empty `SEQUENCE {}`, SHA-256/384/512 `RSAES-OAEP-params`, absent parameters) and `id-ea-rsa` SPKIs with an `INTEGER` `KeySize` across `rind::rsa::EncryptingKey::from_spki`, `rind_aws_lc_rs::rsa::PublicEncryptingKey::from_der`, and `rind_aws_lc_rs::rsa::PublicKey::from_der`.
4. Re-extract with Aeneas and update RSA / OAEP Lean proofs (`Rsa`, `RsaOaepLoad`, `Der/Keys`) on Linux; verify with `just prove lean --changed` and `just ci`.

## Hosts

- linux - Lean proof checking and Aeneas extraction run on Linux

## Related

- [Harden rind::rsa key floors, OID separation, component accessors, and OAEP plaintext zeroing](/quest/m4/api-cleanup/rsa-key-floors-and-oid-separation.md) - splits `id-RSAES-OAEP` off `rind::rsa::{KeyPair, PublicKey}` while keeping permissive loading for `rind-aws-lc-rs` under `rind::rsa::legacy`
