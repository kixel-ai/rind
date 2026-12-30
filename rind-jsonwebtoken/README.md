<h1 align="center">rind-jsonwebtoken</h1>

[![Latest release](https://img.shields.io/crates/v/rind-jsonwebtoken)](https://crates.io/crates/rind-jsonwebtoken)
[![Documentation](https://img.shields.io/docsrs/rind-jsonwebtoken)](https://docs.rs/rind-jsonwebtoken/)

This crate provides an integration between [jsonwebtoken](https://github.com/Keats/jsonwebtoken) and [rind](https://github.com/kixel-ai/rind/), fast cryptography with proofs in Lean.

Leave jsonwebtoken's `aws_lc_rs` and `rust_crypto` features off, and add this crate:

```toml
[dependencies]
jsonwebtoken = "12"
rind-jsonwebtoken = "12"
```

Use it like:

```rust
rind_jsonwebtoken::DEFAULT_PROVIDER.install_default().unwrap();
```

And then use jsonwebtoken as normal.
`rind_jsonwebtoken::DEFAULT_PROVIDER` stands in for jsonwebtoken's `crypto::aws_lc::DEFAULT_PROVIDER`.
It signs and verifies HS256/384/512, ES256/384, RS256/384/512, PS256/384/512, and EdDSA, and implements the key utilities jsonwebtoken needs for JWKs.

## What rind cannot back

Nothing: it backs every algorithm jsonwebtoken names.

## Behaves differently

- RSA verification refuses a `SubjectPublicKeyInfo` that names the encryption-only `id-RSAES-OAEP` algorithm.
- An ES256 or ES384 public key given as a `SubjectPublicKeyInfo` is read strictly: one with bytes after it, or whose curve is written out as domain parameters rather than named, is refused, which jsonwebtoken's `aws_lc` provider takes. A bare point, uncompressed, compressed, or X9.62 hybrid, is taken as it takes one.

## WebAssembly

It builds for `wasm32-wasip2` and `wasm32-unknown-unknown`, the browser, where
rind needs its JavaScript random source, `getrandom = { version = "0.4",
features = ["wasm_js"] }`. [docs/platforms.md](https://github.com/kixel-ai/rind/blob/main/docs/platforms.md) lists what each adapter's
upstream needs there too, and why rind's constant-time checks do not cover wasm.

License: Apache-2.0 OR ISC OR MIT-0
