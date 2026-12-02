# rind-signature

[RustCrypto](https://github.com/RustCrypto)'s [`signature`](https://crates.io/crates/signature) 2 traits on [rind](https://github.com/kixel-ai/rind), so code generic over `Signer` and `Verifier` runs on rind by naming a different type. Each type is a thin wrapper that calls rind: this crate adds no primitive and no encoding, and handles a secret only by passing it to rind. A signing key is only rind's key pair, whose drop wipes its whole value, public key included, so the wrapper keeps no copy of either; since rind's key pair is not `Clone`, a clone of an Ed25519 or ECDSA key remakes it from its seed or scalar. Each module keeps the names, paths, and re-exports of the RustCrypto crate it stands in for: `ed25519` (`ed25519_dalek`'s `SigningKey`, `VerifyingKey`, `Signature`, `Signer`, `Verifier`, `SignatureError` and length constants), `p256::ecdsa`, `p384::ecdsa` and `p521::ecdsa` (with `signature::{self, Error}`), and `rsa::{pkcs1v15, pss}`, so `use p256::ecdsa::{signature::Signer, SigningKey}` becomes `use rind_signature::p256::ecdsa::{signature::Signer, SigningKey}`. `tests/upstream.rs` builds those crates' examples with only the crate in each path swapped.

Each module has a feature named after the crate it stands in for, `ed25519`, `p256`, `p384`, `p521`, and `rsa`, all on by default, so a build that needs only some leaves the others' dependencies out. `std`, also on by default as in those crates, implements `std::error::Error` for `signature::Error`; a `no_std` build turns default features off and names the modules it wants. Since this crate takes `signature`'s `rand_core` feature, `std` also turns on `rand_core` 0.6's getrandom 0.2, which in the browser (`wasm32-unknown-unknown`) needs its own JavaScript source: add `getrandom-02 = { package = "getrandom", version = "0.2", features = ["js"] }`.

This crate adapts one upstream, `signature`, and its version begins with that crate's breaking part: a new major of `signature` is a new major of `rind-signature`, and of no other adapter. Both majors are maintained, from separate branches:

| `rind-signature` | `signature` | with | branch |
|---|---|---|---|
| 3.x | 3 | `ed25519-dalek` 3, `p256`/`p384`/`p521` 0.14, `rsa` 0.10, `ml-dsa` 0.1 | `main` |
| 2.x | 2 | `ed25519-dalek` 2, `p256`/`p384`/`p521` 0.13, `rsa` 0.9 | [`rustcrypto-prev`](https://github.com/kixel-ai/rind/tree/rustcrypto-prev) |

The 2.x line is this crate on the `rustcrypto-prev` branch; it never reaches `main`. It is a port of the 3.x line with the same structure, so a fix lands on both.

RSA names its hashes with rind-digest 0.10's `sha2` types, as `rsa` names them with `sha2`'s, so `rind_signature::rsa::pkcs1v15::VerifyingKey<rind_digest::sha2::Sha256>` is the type to swap in for `rsa::pkcs1v15::VerifyingKey<sha2::Sha256>`.

```toml
[dependencies]
rind-signature = "2"
```

```rust
use rind_signature::ed25519::{Signer, SigningKey, Verifier};

let key = SigningKey::from_bytes(&[7; 32]);
let signature = key.sign(b"message");
key.verifying_key().verify(b"message", &signature).unwrap();
```

## What rind cannot back

- Ed25519: `Ed25519ph`, context signatures and `Context`, so `DigestSigner` and `DigestVerifier`: rind signs pure Ed25519 only. `SigningKey::as_bytes`, since rind's key pair lends no view of its seed (`to_bytes` copies it out). `verify_strict`, `is_weak`, `verify_batch`, the `hazmat` module and the Montgomery and Edwards point conversions, for which rind has no public curve arithmetic. `verify` refuses a small-order public key, which `ed25519_dalek`'s `verify` accepts and its `verify_strict` refuses, and accepts a small-order `R`, as `verify` does and `verify_strict` does not. `pkcs8` and serde (rind has its own PKCS#8 on its key types). `Copy` on `VerifyingKey`, which wraps rind's public key.
- ECDSA: the generic `ecdsa::SigningKey<C>` and `ecdsa::VerifyingKey<C>` (each curve has its own type under the module path its RustCrypto crate uses), and the curve crates' other modules and types, such as `p256::PublicKey`, `p256::SecretKey` and `p256::ecdh`: rind has no public curve arithmetic. RFC 6979 deterministic signing: rind signs with a random nonce, so a signature differs from RustCrypto's for the same key and message, and verifies under it. `RandomizedSigner` and other signing from a caller's random source, which rind's ECDSA does not take. `Prehash`, `DigestSigner` and `RecoveryId` with recoverable signing and verification, `SignatureWithOid`, PKCS#8 and PEM, and serde. `p256::ecdsa`'s `SigningKey::random`, `VerifyingKey::{from_encoded_point, to_encoded_point}` and `From<&SigningKey> for VerifyingKey` are offered on every curve, and `Signer` and `Verifier` for `DerSignature` and `to_sec1_bytes` on P-256 and P-384 only, and `SigningKey::verifying_key` returns the key by value on P-521 and a reference on the others, as upstream does, since `p521::ecdsa` 0.13 is its own newtype pair without them (code written for it infers `key.sign(msg)` as the fixed-width signature, which a second `Signer` would make ambiguous); `from_affine`, `as_affine` and `as_nonzero_scalar`, which need rind's missing curve arithmetic, are not. A verifying key takes a SEC1 point uncompressed, compressed, or compact, as RustCrypto's does, decompressing it through rind's key agreement public key.
- ML-DSA: not offered. No published `ml-dsa` works with stable `signature` 2: 0.0.x builds on a `signature` 2.3 pre-release, which `signature = "2.2"` cannot unify with, and 0.1 takes `signature` 3, which `rind-signature` 3.x backs.
- RSA signing: this line has no `SigningKey`, in either scheme, where 3.x has them. Reading a private key out of `rsa` 0.9 means reading integers `num-bigint-dig` keeps in storage that trims and sizes itself by the secret, so any import would run in time that depends on the key and could not be checked under ctgrind, which AGENTS.md requires of secret-handling code; sign with rind's own `rsa::KeyPair` instead, which takes the key as PKCS#8 and signs in constant time. Verification takes public keys only, so `VerifyingKey` is offered for both schemes. A modulus under 2048 bits or over 8192 bits (rind refuses it, `rsa` accepts it), and so `new`, `new_with_salt_len` and `new_with_auto_salt_len`, which cannot fail in `rsa` and here are `try_new`, `try_new_with_salt_len` and `try_new_with_auto_salt_len`, and `pss`'s `From<RsaPublicKey>`, here `TryFrom`; `pkcs1v15`'s `From<RsaPublicKey>` and `new_unprefixed`, since rind verifies only the DER-prefixed signatures `VerifyingKey::new` takes, where `From` takes unprefixed ones; `DigestVerifier`, `PrehashVerifier`, encryption, key generation, PKCS#8 and serde. Keys bounded by upstream's `Digest + AssociatedOid`: they take a sealed `Hash`, which rind-digest's `Sha256`, `Sha384`, and `Sha512` implement. `rsa` 0.9's `Signature::to_bytes` panics on the signature made of an empty slice, in its own verifiers too; `Verifier::verify` here refuses it with an error.
