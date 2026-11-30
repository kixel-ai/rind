# [S] rind-aws-lc-rs reads Ed25519, RSA, and ML-DSA public keys in a SubjectPublicKeyInfo as aws-lc does

## Goal

rind-aws-lc-rs's `signature::ParsedPublicKey` and `UnparsedPublicKey` take an Ed25519, RSA, or ML-DSA key in a `SubjectPublicKeyInfo` that has bytes after it, as aws-lc-rs does, so no documented difference remains in how the adapter reads a `SubjectPublicKeyInfo`. rind's own `from_spki` for each keeps refusing the bytes.

## Plan

Found while making rind-aws-lc-rs read an EC `SubjectPublicKeyInfo` as aws-lc does ([kixel-ai/rind#1230](https://github.com/kixel-ai/rind/pull/1230)). aws-lc-rs's `parse_rfc5280_public_key` calls `EVP_parse_public_key` and never checks that the input is used up, for every key type, but #1230 changed only the EC and X25519 readers, in `rind-aws-lc-rs/src/spki.rs`. Measured there, with a generated key's `SubjectPublicKeyInfo` followed by `30 00 ff`: aws-lc-rs's `ParsedPublicKey::new` takes Ed25519, RSA (`RSA_PKCS1_2048_8192_SHA256`), and ML-DSA-44, and rind-aws-lc-rs refuses all three.

Follow the maintainer's 2026-11-29 answer in #1228: the adapter loosens, rind's own `from_spki` stays strict. Extend `spki.rs`'s outer-structure reader to cut the key's `SubjectPublicKeyInfo` to its own length before the adapter calls rind's `from_spki` (`signature.rs`'s Ed25519 path, `rsa.rs`, `pqdsa.rs`), test each against aws-lc-rs with the bytes after it, and keep a refusal where aws-lc also refuses it. Check `rsa::PublicKey::from_der` and the RSA-OAEP `PublicEncryptingKey::from_der` too, which call the same reader.

The maintainer settled the neighboring questions on [#1230](https://github.com/kixel-ai/rind/pull/1230#issuecomment-7267800042): hybrid points in the Lean-covered ECDSA paths belong to `ecdsa-hybrid-public-key`, and `hpke`'s NIST suites refuse a hybrid recipient public key and accept a hybrid `enc` as sent. Neither changes this quest.
