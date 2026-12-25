<h1 align="center">rind-rustls</h1>
<img width="40%" align="right" src="https://rind.kixel.me/logo.png">

[![Latest release](https://img.shields.io/crates/v/rind-rustls)](https://crates.io/crates/rind-rustls)
[![Documentation](https://img.shields.io/docsrs/rind-rustls)](https://docs.rs/rind-rustls/)

This crate provides an integration between [rustls](https://github.com/rustls/rustls) and [rind](https://github.com/kixel-ai/rind/), a fork of [Graviola](https://github.com/ctz/graviola/).

Its API is rustls's `crypto::aws_lc_rs` provider's, item for item, so
replacing `rustls::crypto::aws_lc_rs` with `rind_rustls` changes no other code.

Pick the change that fits:

- **A binary that uses rustls**, directly or through a crate such as reqwest:
  [install the provider](#install-it) once at startup.
- **A library**: [pass the provider](#pass-it-to-one-config) to each config, and leave the process default to the binary.
- **A binary whose dependencies hard-wire ring or aws-lc-rs**, such as sqlx:
  patch them with [rind-ring](https://github.com/kixel-ai/rind/blob/main/rind-ring/README.md#patch-a-whole-tree) or [rind-aws-lc-rs](https://github.com/kixel-ai/rind/blob/main/rind-aws-lc-rs/README.md#patch-a-whole-tree) instead.

## Install it

Turn off rustls's default features, which compile aws-lc-rs, and add this crate:

```toml
[dependencies]
rustls = { version = "0.23", default-features = false, features = ["std", "tls12", "logging"] }
rind-rustls = "0.23"
```

Install it before anything builds a TLS config:

```rust
rind_rustls::default_provider().install_default().unwrap();
```

And then use rustls as normal.

A second `install_default` in one process fails, so that `unwrap` panics in the
second test of a test binary. Tests can install it through a helper that
ignores the error:

```rust
fn install_rind() {
    let _ = rind_rustls::default_provider().install_default();
}
```

## Pass it to one config

A library should not install a process default. It can pass the provider to
each config it builds:

```rust
use std::sync::Arc;

let config = rustls::ClientConfig::builder_with_provider(Arc::new(rind_rustls::default_provider()))
    .with_safe_default_protocol_versions()
    .unwrap()
    .with_root_certificates(rustls::RootCertStore::empty())
    .with_no_client_auth();
```

## Crates above rustls

Each turns on a crypto library by default. These lines leave it off. For
reqwest, install the provider as above:

```toml
[dependencies]
reqwest = { version = "0.13", default-features = false, features = ["rustls-no-provider"] }
rind-rustls = "0.23"
```

For hyper-rustls, pass it to a `with_provider_and_*` method of
`HttpsConnectorBuilder`, such as `with_provider_and_webpki_roots`:

```toml
[dependencies]
hyper-rustls = { version = "0.27", default-features = false, features = ["http1", "tls12", "webpki-roots"] }
rind-rustls = "0.23"
```

For tokio-rustls, give its `TlsConnector` or `TlsAcceptor` a config built on
the provider:

```toml
[dependencies]
tokio-rustls = { version = "0.26", default-features = false, features = ["logging", "tls12"] }
rind-rustls = "0.23"
```

For TLS 1.3 alone, turn off this crate's `tls12` feature too:

```toml
[dependencies]
rustls = { version = "0.23", default-features = false, features = ["std"] }
rind-rustls = { version = "0.23", default-features = false, features = ["std"] }
```

[docs/migrating/guide.md](https://github.com/kixel-ai/rind/blob/main/docs/migrating/guide.md#crates-with-their-own-crypto-backend)
lists more crates and the features of each that avoid ring and aws-lc-rs.
Neither command should then print a tree:

```sh
cargo tree --target all -e normal,build -i ring
cargo tree --target all -e normal,build -i aws-lc-rs
```

A dependency that turns on rustls's `aws_lc_rs` or `ring` feature still
compiles that library.

## Small records on Apple silicon

On Apple's platforms, rind turns data-independent timing (DIT) on and off
around each call that handles a secret, and rustls seals or opens each record
in its own call. On an M4 that adds about 40 ns to each seal and open, half
again the time of sealing and opening a 64-byte record. To pay it once,
depend on rind and hold
[`rind::cpu::Dit::hold()`](https://docs.rs/rind/latest/rind/cpu/struct.Dit.html)
around a batch of rustls calls, such as one pass of a connection's read and
write loop. The guard stays on its thread, so an async task holds it only
between `.await`s. Elsewhere rind sets no DIT and the guard does nothing.

## What rind cannot back

Every item of rustls's `crypto::aws_lc_rs` provider is backed, but not
rustls's `fips` feature: rind has no validated FIPS 140-3 module, so this
crate has no `fips` feature and every `fips()` is `false`.

## Behaves differently

- `default_provider()` puts ChaCha20-Poly1305 first on a CPU where rind runs
  AES without CPU instructions, for speed.
- `DEFAULT_CIPHER_SUITES` and `ALL_CIPHER_SUITES` list AES-128-GCM before
  AES-256-GCM, for speed.
- `hpke`'s NIST suites refuse a compressed or X9.62 hybrid (`0x06`/`0x07`)
  public key, which RFC 9180 does not define, where upstream seals to one a
  message no recipient opens.
- `Ticketer` seals tickets with XChaCha20-Poly1305, where upstream's uses
  RFC 5077's AES-256-CBC and HMAC-SHA256.
- `sign::any_supported_type` refuses a PKCS#8 private key with bytes after its
  structure, where upstream's takes it.

## Without `std`

Turn off this crate's and rustls's default features for a target without
`std`. As in rustls, `std` gates `Ticketer`. rind still needs a global
allocator; [docs/platforms.md](https://github.com/kixel-ai/rind/blob/main/docs/platforms.md)
says what else such a target needs.

## WebAssembly

rind-rustls builds for `wasm32-wasip2`, where CI runs its tests under
wasmtime, and for `wasm32-unknown-unknown`, the browser, where CI runs them
in Node. rustls's aws-lc-rs
provider builds for neither, and its ring one needs a C compiler targeting
wasm. In the browser, turn on rind's JavaScript random source, `getrandom = {
version = "0.4", features = ["wasm_js"] }`, and give rustls a clock, as any
provider needs, such as `rustls-pki-types = { version = "1", features =
["web"] }`. rind's constant-time checks do not cover wasm; [docs/platforms.md](https://github.com/kixel-ai/rind/blob/main/docs/platforms.md)
says why.

License: Apache-2.0 OR ISC OR MIT-0
