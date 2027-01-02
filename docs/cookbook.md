# Rind cookbook

These recipes use the public API on Rind's `main` branch. Each Rust example
runs as a doctest. For a released crate, check your version's
[Rust API documentation](https://docs.rs/rind). For library adapters, see
[Integrations](#integrations).

## Seal and open a message

`RandomizedNonceKey` uses XChaCha20-Poly1305 and generates a 24-byte nonce per
seal. Send the nonce with the ciphertext and tag. The opener takes the same
associated data, in any number of parts, and returns the authenticated
plaintext slice. Truncate a `Vec` to that length before passing it on.

```rust
use rind::{aead, rand};

fn main() -> Result<(), rind::Error> {
    let mut key_bytes = [0; 32];
    rand::fill(&mut key_bytes)?;
    let key = aead::RandomizedNonceKey::new(&key_bytes);

    let aad: &[&[u8]] = &[b"record header"];
    let mut record = b"private payload".to_vec();
    let nonce = key.seal_in_place_append_tag(aad, &mut record)?;

    // The nonce travels with the message.
    let received = aead::RandomNonce::try_from(nonce.as_ref())?;
    let plaintext_len = key.open_in_place(received.as_bytes(), aad, &mut record)?.len();
    record.truncate(plaintext_len);
    assert_eq!(record, b"private payload");
    Ok(())
}
```

For a protocol that specifies a base IV and a record counter, derive each
nonce with `Nonce::from_sequence`. Keep a separate traffic key per direction.
Advance the counter after each seal and rekey before it can wrap or the
algorithm's usage limit is reached. If the protocol keeps no counter of its
own, `NonceCounter` counts for the sealer. It starts at 0, and a repeated nonce
breaks AES-GCM and ChaCha20-Poly1305, so make one per key, and a new key after a
restart.

```rust
use rind::{aead, rand};

fn main() -> Result<(), rind::Error> {
    let mut key_bytes = [0; 32];
    let mut iv = [0; 12];
    rand::fill(&mut key_bytes)?;
    rand::fill(&mut iv)?;
    let key = aead::Key::<aead::Aes256Gcm>::new(&key_bytes);

    let sequence = 0;
    let aad: &[&[u8]] = &[b"record header"];
    let mut record = b"private payload".to_vec();
    key.seal_in_place_append_tag(aead::Nonce::from_sequence(&iv, sequence), aad, &mut record)?;

    // The opener derives the same nonce from its own count.
    let nonce = aead::Nonce::from_sequence(&iv, sequence);
    let plaintext = key.open_in_place(nonce.as_ref(), aad, &mut record)?;
    assert_eq!(plaintext, b"private payload");
    Ok(())
}
```

## Agree on keys with X25519 and HKDF

X25519 produces a shared secret. Authenticate the peer keys in your protocol.
Run HKDF with the protocol's salt and a distinct label for each key purpose and
traffic direction. After the label, add both public keys or
your protocol's transcript to `info`: several encodings of an X25519 public key give the same
secret, so the secret alone doesn't show that both peers saw the same keys.
Use `expand` for a typed Rind key and `fill` for output bytes.

```rust
use core::marker::PhantomData;
use rind::{aead, agreement, constant_time, hkdf, rand};

fn main() -> Result<(), rind::Error> {
    let alice = agreement::PrivateKey::generate(&agreement::X25519)?;
    let bob = agreement::PrivateKey::generate(&agreement::X25519)?;
    let (alice_public, bob_public) = (alice.public_key(), bob.public_key());
    let alice_secret = alice.agree(bob_public.as_ref())?;
    let bob_secret = bob.agree(alice_public.as_ref())?;
    // Both peers name the keys in the same order. Each is 32 bytes.
    let keys = [alice_public.as_ref(), bob_public.as_ref()].concat();

    // Both peers use the same public salt.
    let mut salt_bytes = [0; 32];
    rand::fill(&mut salt_bytes)?;
    let salt = hkdf::Salt::new(&hkdf::HKDF_SHA256, &salt_bytes);
    let alice_prk = salt.extract(alice_secret.as_ref());
    let bob_prk = salt.extract(bob_secret.as_ref());

    let _traffic_key = alice_prk.expand(
        &[b"example/v1 alice to bob", &keys],
        PhantomData::<aead::Key<aead::Aes256Gcm>>,
    );
    let mut alice_export = [0; 32];
    let mut bob_export = [0; 32];
    alice_prk.fill(&[b"example/v1 exporter", &keys], &mut alice_export)?;
    bob_prk.fill(&[b"example/v1 exporter", &keys], &mut bob_export)?;
    constant_time::verify(&alice_export, &bob_export)?;
    Ok(())
}
```

## Hash a transcript at two points

Use `fork_finish` to read a running hash and keep adding bytes. The marker
type selects the hash and fixes the size of the byte array that `as_bytes`
returns. Use `finish` for the last digest.

```rust
use rind::digest::{self, Context, Sha256};

let mut transcript = Context::<Sha256>::new();
transcript.update(b"request");
let request = transcript.fork_finish();
let bytes: &[u8; 32] = request.as_bytes();
assert_eq!(bytes, digest::digest::<Sha256>(b"request").as_bytes());

transcript.update(b"response");
assert_eq!(
    transcript.finish().as_bytes(),
    digest::digest::<Sha256>(b"requestresponse").as_bytes(),
);
```

## Verify a fixed-length truncated HMAC

When a protocol specifies a truncated tag, compare the received tag with
the same fixed-length prefix of a freshly computed tag. Use
`constant_time::verify` for that comparison and `hmac::verify` for full tags.

```rust
use rind::{constant_time, hmac, rand};

fn main() -> Result<(), rind::Error> {
    const TAG_LEN: usize = 16;
    let mut key_bytes = [0; 32];
    rand::fill(&mut key_bytes)?;
    let key = hmac::Key::new(&hmac::HMAC_SHA256, &key_bytes);
    let message = b"authenticated message";

    let sent = hmac::sign(&key, message);
    let received = &sent.as_ref()[..TAG_LEN];
    let expected = hmac::sign(&key, message);
    constant_time::verify(&expected.as_ref()[..TAG_LEN], received)?;
    Ok(())
}
```

## Sign and verify

Load a SubjectPublicKeyInfo DER encoding with `from_spki`. For RSA
`RSAPublicKey` DER, use `rsa::PublicKey::from_pkcs1`. Pick the expected
signature algorithm from the protocol and load verification keys from a
trusted source.

```rust
use rind::ed25519;

fn main() -> Result<(), rind::Error> {
    let signing_key = ed25519::KeyPair::generate()?;
    let spki = signing_key.public_key().to_spki();
    let verifying_key = ed25519::PublicKey::from_spki(spki.as_ref())?;
    let message = b"message to sign";
    let signature = signing_key.sign(message);
    verifying_key.verify(message, signature.as_ref())
}
```

`rind::KeyPair::from_pkcs8` identifies the key algorithm in PKCS#8. Match
the variant your application accepts. The RSA variant holds a
`Boxed<rsa::KeyPair>`, which dereferences to the underlying key.

```rust
use rind::{Boxed, Error, KeyPair, rsa};

fn main() -> Result<(), Error> {
    let pkcs8 = rsa::KeyPair::generate(rsa::KeySize::Rsa2048)?.to_pkcs8();
    let key: Boxed<rsa::KeyPair> = match KeyPair::from_pkcs8(pkcs8.as_ref())? {
        KeyPair::Rsa(key) => key,
        _ => return Err(Error::Unsupported),
    };
    let verifying_key = rsa::PublicKey::from_pkcs1(key.public_key().as_ref())?;
    let message = b"message to sign";
    let signature = key.sign(&rsa::sign::PSS_SHA256, message)?;
    verifying_key.verify(&rsa::verify::PSS_SHA256, message, signature.as_ref())
}
```

ML-DSA's sign and verify calls take a matching context of at most 255 bytes.
Use the context specified by your protocol. ML-DSA uses the default
`ml-dsa` Cargo feature.

```rust
fn main() -> Result<(), rind::Error> {
    use rind::ml_dsa::{Context, KeyPair, MlDsa65, PublicKey};

    let key = KeyPair::<MlDsa65>::generate()?;
    let spki = key.public_key().to_spki();
    let verifying_key = PublicKey::<MlDsa65>::from_spki(spki.as_ref())?;
    let context = Context::new(b"example/v1 receipts")?;
    let message = b"receipt";
    let signature = key.sign(context, message)?;
    verifying_key.verify(context, message, signature.as_ref())
}
```

## Hash and verify passwords

Generate a fresh salt for each password. Store the algorithm, its cost
parameters, the salt, and the full derived hash together. At login, derive
and compare with `verify` using the stored settings and the submitted password.

PBKDF2 verification requires at least one HMAC output, which is 32 bytes for
HMAC-SHA256. The example uses the iteration count in the
[OWASP PBKDF2 guidance](https://cheatsheetseries.owasp.org/cheatsheets/Password_Storage_Cheat_Sheet.html#pbkdf2).

```rust
use core::num::NonZeroU32;
use rind::{pbkdf2, rand};

fn main() -> Result<(), rind::Error> {
    let mut salt = [0; 16];
    rand::fill(&mut salt)?;
    let iterations = NonZeroU32::new(600_000).unwrap();
    let password = pbkdf2::Secret::new(&pbkdf2::PBKDF2_HMAC_SHA256, b"example password");
    let mut stored_hash = [0; 32];
    password.derive(iterations, &salt, &mut stored_hash)?;
    password.verify(iterations, &salt, &stored_hash)
}
```

## Integrations

- For TLS and HTTP clients, see [the rustls provider](../rind-rustls/README.md)
  and [the dependency patch fixture](../patch/fixture/Cargo.toml).
- For certificate generation, see [the rcgen adapter](../rind-rcgen/README.md).
- For WebAssembly and `no_std`, see [platform setup](platforms.md),
  [supplying randomness](randomness.md), and
  [the WebAssembly build fixture](../admin/wasm-fixture/Cargo.toml).
