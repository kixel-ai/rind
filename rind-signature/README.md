# rind-signature

[RustCrypto](https://github.com/RustCrypto)'s [`signature`](https://crates.io/crates/signature) 2 traits on [rind](https://github.com/kixel-ai/rind), so code generic over `Signer` and `Verifier` runs on rind by naming a different type. Each type is a thin wrapper that calls rind: this crate adds no primitive and no encoding, and handles a secret only by passing it to rind. A signing key is only rind's key pair, whose drop wipes its whole value, public key included, so the wrapper keeps no copy of either; since rind's key pair is not `Clone`, a clone of an Ed25519 or ECDSA key remakes it from its seed or scalar, and RSA's clones share one key pair, wiped when the last drops. Each module keeps the names, paths, and re-exports of the RustCrypto crate it stands in for: `ed25519` (`ed25519_dalek`'s `SigningKey`, `VerifyingKey`, `Signature`, `Signer`, `Verifier`, `SignatureError` and length constants), `p256::ecdsa`, `p384::ecdsa` and `p521::ecdsa` (with `signature::{self, Error}`), and `rsa::{pkcs1v15, pss}`, so `use p256::ecdsa::{signature::Signer, SigningKey}` becomes `use rind_signature::p256::ecdsa::{signature::Signer, SigningKey}`. `tests/upstream.rs` builds those crates' examples with only the crate in each path swapped.

Each module has a feature named after the crate it stands in for, `ed25519`, `p256`, `p384`, `p521`, and `rsa`, all on by default, so a build that needs only some leaves the others' dependencies out. On a target without SSE, such as `x86_64-unknown-none`, the `rsa` feature's `sha2` dependency builds only with `--cfg sha2_backend="soft"`; the other features need nothing.

This crate adapts one upstream, `signature`, and its version begins with that crate's breaking part: a new major of `signature` is a new major of `rind-signature`, and of no other adapter. Both majors are maintained, from separate branches:

| `rind-signature` | `signature` | with | branch |
|---|---|---|---|
| 3.x | 3 | `ed25519-dalek` 3, `p256`/`p384`/`p521` 0.14, `rsa` 0.10, `ml-dsa` 0.1 | `main` |
| 2.x | 2 | `ed25519-dalek` 2, `p256`/`p384`/`p521` 0.13, `rsa` 0.9 | [`rustcrypto-prev`](https://github.com/kixel-ai/rind/tree/rustcrypto-prev) |

The 2.x line is this crate on the `rustcrypto-prev` branch; it never reaches `main`. It is a port of the 3.x line with the same structure, so a fix lands on both.

RSA names its hashes with rind-digest 0.10's `sha2` types, as `rsa` names them with `sha2`'s, so `rind_signature::rsa::pkcs1v15::SigningKey<rind_digest::sha2::Sha256>` is the type to swap in for `rsa::pkcs1v15::SigningKey<sha2::Sha256>`.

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
- ECDSA: the generic `ecdsa::SigningKey<C>` and `ecdsa::VerifyingKey<C>` (each curve has its own type under the module path its RustCrypto crate uses), and the curve crates' other modules and types, such as `p256::PublicKey`, `p256::SecretKey` and `p256::ecdh`: rind has no public curve arithmetic. RFC 6979 deterministic signing: rind signs with a random nonce, so a signature differs from RustCrypto's for the same key and message, and verifies under it. `RandomizedSigner`, `Generate` and other signing from a caller's random source, which rind's ECDSA does not take. `Prehash`, `DigestSigner` and `RecoveryId` with recoverable signing and verification, `SignatureWithOid`, PKCS#8 and PEM, and serde. `p521::ecdsa` 0.13 is its own newtype pair that offers no `Signer` or `Verifier` for `DerSignature`, no `to_sec1_bytes`, and no inherent `verifying_key` on its `SigningKey`; rind's P-521 keys offer all three as the P-256 and P-384 ones do, a superset of upstream's that a swap does not trip over. `to_encoded_point` and `from_encoded_point` are not offered on any curve. A verifying key takes a SEC1 point compressed or not, as RustCrypto's does, decompressing it through rind's key agreement public key.
- ML-DSA: not offered. No release of the `ml-dsa` crate that is not a pre-release implements `signature` 2: `ml-dsa` 0.1 takes `signature` 3, which `rind-signature` 3.x backs.
- RSA: a modulus under 2048 bits or over 8192 bits (rind refuses it, `rsa` accepts it), and so `new`, `new_with_salt_len`, `new_with_auto_salt_len` and `From<RsaPublicKey>` (and `From<RsaPrivateKey>`), which cannot fail in `rsa` and here are `try_new`, `try_new_with_salt_len`, `try_new_with_auto_salt_len` and `TryFrom`; `RandomizedSigner`; `Generate`, encryption, PKCS#8 and serde. Keys bounded by upstream's `Digest + AssociatedOid`: they take a sealed `Hash`, which rind-digest's `Sha256`, `Sha384`, and `Sha512` implement. A signing key is made from `rsa`'s `RsaPrivateKey` by reading its private integers, and the CRT values `rsa` precomputed, into rind's component loader through buffers wiped on drop. Unlike 3.x, this import is not constant time and has no ctgrind test: `rsa` 0.9 keeps each integer as a `num-bigint-dig` `BigUint`, whose storage is private and whose arithmetic and `to_bytes_be` run in time that depends on the integer, so the key was already variable-time inside `rsa` before rind reads it, and the import adds no leak beyond that; signing then runs in rind, in constant time, which `rsa` 0.9 does not (RUSTSEC-2023-0071). The `RsaPrivateKey` it consumes drops as `rsa` drops it. A key whose precomputed values were cleared is refused until `precompute` restores them. `rsa` 0.9's `Signature::to_bytes` panics on the signature made of an empty slice, in its own verifiers too; `Verifier::verify` here refuses it with an error. rind's key pair is the only copy this crate keeps.
