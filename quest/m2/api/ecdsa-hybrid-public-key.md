# [M] ECDSA public keys and key pair loaders take an X9.62 hybrid point, with the Lean proofs restated

## Goal

`ecdsa::PublicKey::new`, `ecdsa::KeyPair::from_scalar_and_public_key`, and the PKCS#8 and SEC1 key pair loaders take an X9.62 hybrid public key (`0x06`/`0x07`, then x and y, the prefix's low bit equal to y's parity), as aws-lc-rs does and as `ecdsa::PublicKey::from_spki` and ECDH's `agreement::PublicKey::new` already do. rind-aws-lc-rs drops the raw-hybrid shim in `signature.rs` and the README line naming the difference.

## Plan

Left out of [kixel-ai/rind#1230](https://github.com/kixel-ai/rind/pull/1230) because Lean proves the code that refuses it: `proofs/Rind/X86_64/EcdsaDispatch.lean` quotes `ecdsa::PublicKey::new` (checked by `check_quote` in `admin/prove`), its theorems `p256_ecdsa_public_key_new` and `p384_ecdsa_public_key_new` assert that it refuses a point that does not start `0x04`, and `sec1::is_public_key`, which the key pair loaders call, is translated by Aeneas and unfolded by `sec1_is_public_key_spec`.

Let `sec1::uncompressed` (which already rewrites a hybrid point to `0x04` in `sec1::hybrid`) back `new` and `is_public_key`, update the quote, restate the three Lean theorems to say hybrid and compressed points are taken exactly when they decode to a curve point, and run the `lean` job (about 90 minutes) on the branch before queueing. Then drop the adapter-side rewrite in `rind-aws-lc-rs/src/signature.rs` and the hybrid refusals in `rind-ring`, `rind-signature`, `rind-rcgen`, and `fuzz/fuzzer/keys.rs`, `rind-openmls`, keeping each adapter's refusal where its upstream refuses it.

The maintainer settled the scope on [#1230](https://github.com/kixel-ai/rind/pull/1230#issuecomment-7267800042): this quest takes the hybrid point in those paths and restates the proofs, and #1230 landed without them. The same answer fixes `hpke`'s NIST suites, which this quest leaves alone: a hybrid recipient public key stays refused and a hybrid `enc` stays accepted as sent, as aws-lc-rs does.

Fix the docs on `ecdsa::PublicKey::new` and `from_spki` (and `rind-fips`'s copy in `signature/ecdsa.rs`) in the same change: they name only the compressed point, though `from_spki` already takes a hybrid one. They sit in the quoted item, so editing them restates the quote in `EcdsaDispatch.lean`. Also route a bare `0x02`/`0x03`/`0x06`/`0x07` ES256/ES384 point in `rind-jsonwebtoken` through `agreement::PublicKey::new`, as `rind-aws-lc-rs/src/signature.rs` does, since jsonwebtoken's aws_lc provider takes it and the README claims no differences.
