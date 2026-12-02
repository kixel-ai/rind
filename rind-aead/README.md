# rind-aead

[RustCrypto](https://github.com/RustCrypto)'s [`aead`](https://crates.io/crates/aead) 0.5 traits on [rind](https://github.com/kixel-ai/rind), so code generic over `Aead` and `AeadInPlace` runs on rind by naming a different type. Each type is a thin wrapper that calls rind: this crate adds no primitive and no encoding, and handles a secret only by passing it to rind, apart from a copy of each key's bytes that a clone expands again, since rind's key is not `Clone` as upstream's types are; the copy is wiped on drop. Each module keeps the path, names, and re-exports of the RustCrypto crate it stands in for: `aes_gcm` (`Aes128Gcm`, `Aes256Gcm`, `Nonce`, `Tag`, and `aead::{self, AeadCore, AeadInPlace, Error, Key, KeyInit, KeySizeUser}`) and `chacha20poly1305` (`ChaCha20Poly1305`, `Key`, `Nonce`, `Tag`, and the same re-exports with `consts` for `Key`), with their `alloc`, `getrandom`, `rand_core`, `std`, `stream` and `arrayvec` features, which turn on `aead`'s, so `Aes256Gcm::generate_key(OsRng)` and `Aes256Gcm::generate_nonce(&mut OsRng)` work as in `aes-gcm`. `tests/upstream.rs` builds those crates' examples with only the crate in each path swapped.

This crate adapts one upstream, `aead`, and its version begins with that crate's breaking part: a new major of `aead` is a new major of `rind-aead`, and of no other adapter. Both majors are maintained, from separate branches:

| `rind-aead` | `aead` | with | branch |
|---|---|---|---|
| 0.6.x | 0.6 | `aes-gcm` 0.11, `chacha20poly1305` 0.11 | `main` |
| 0.5.x | 0.5 | `aes-gcm` 0.10, `chacha20poly1305` 0.10 | [`rustcrypto-prev`](https://github.com/kixel-ai/rind/tree/rustcrypto-prev) |

The 0.5 line is this crate on the `rustcrypto-prev` branch; it never reaches `main`. It is a port of the 0.6 line with the same structure, so a fix lands on both.

```toml
[dependencies]
rind-aead = "0.5"
```

```rust
use rind_aead::chacha20poly1305::{
    ChaCha20Poly1305,
    aead::{Aead, AeadCore, KeyInit, OsRng},
};

let cipher = ChaCha20Poly1305::new(&ChaCha20Poly1305::generate_key(OsRng));
let nonce = ChaCha20Poly1305::generate_nonce(&mut OsRng); // unique per message
let sealed = cipher.encrypt(&nonce, b"hello".as_slice()).unwrap();
assert_eq!(cipher.decrypt(&nonce, sealed.as_slice()).unwrap(), b"hello");
```

## What rind cannot back

- `AesGcm` and `ChaChaPoly1305`, the generic types the aliases name, so AES-192-GCM (`AesGcm<Aes192, U12>`), nonces other than 12 bytes and tags other than 16: each takes its block cipher or stream cipher as a type, and rind has no raw AES block API or ChaCha20 type to fill it with, though `rind::aead` has AES-192-GCM, and `rind::aead::gcm` other nonce and tag lengths, under its own API. Each of `Aes128Gcm`, `Aes256Gcm` and `ChaCha20Poly1305` is a type of its own here.
- `XChaCha20Poly1305` and its `XNonce`: rind offers XChaCha20-Poly1305 only with a nonce it draws itself. `ChaCha8Poly1305`, `ChaCha12Poly1305`, `XChaCha8Poly1305` and `XChaCha12Poly1305` (the `reduced-round` feature), and the `aes` block cipher re-export: rind has no reduced-round ChaCha and no raw AES block API.
- `aes-gcm` and `chacha20poly1305`'s `heapless` feature: `aead` 0.5's `heapless` depends on the unmaintained `atomic-polyfill` ([RUSTSEC-2023-0089](https://rustsec.org/advisories/RUSTSEC-2023-0089)).
- The `zeroize` feature's `ZeroizeOnDrop` marker: rind's keys wipe themselves on drop whatever the features, without it.
- A refused open clears the ciphertext it was given, where RustCrypto leaves the buffer unspecified; an appended tag stays, and a buffer shorter than the tag is refused before anything is cleared.
