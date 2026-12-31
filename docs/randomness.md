# Supplying randomness

No rind call takes a random source: every random byte rind draws comes from
[getrandom](https://docs.rs/getrandom/0.4) 0.4's `getrandom::fill`. An
application that treats its CSPRNG as a port, as a sandbox, a JavaScript
host, or a hexagonal design does, plugs its source into getrandom once for
the whole build, and rind then makes no system call for randomness of its
own.

- To draw from a JavaScript host's Web Crypto (`crypto.getRandomValues`,
  in the browser or Node 19 or later, on `wasm32-unknown-unknown`), turn on rind's
  `wasm_js` feature, which turns on getrandom's. Beside an adapter such as
  rind-rustls, which has no feature of its own for it, depend on rind too:
  `rind = { version = "0.6", default-features = false, features = ["wasm_js"] }`.
  rind-ring's `wasm32_unknown_unknown_js`, ring's name for it, does the same.
- To draw from the application's own source, on any target, use getrandom's
  custom backend, which calls a function the application defines. Set its
  cfg for the whole build, in `.cargo/config.toml` (or as `RUSTFLAGS`):

  ```toml
  [build]
  rustflags = ['--cfg', 'getrandom_backend="custom"']
  ```

  Cargo reads rustflags from one place only: `CARGO_ENCODED_RUSTFLAGS`,
  then `RUSTFLAGS`, then a `[target]` table's, then `[build]`'s, so either
  variable set in CI drops this cfg, and getrandom quietly draws from the
  operating system again.
  Put the cfg wherever the build takes its flags from.

  Then, with `getrandom = "0.4.4"` as a dependency (earlier 0.4 releases
  fail to compile on `wasm32-unknown-unknown` when `wasm_js` is also on, as
  `rind-ring`'s `wasm32_unknown_unknown_js` feature turns it on), define the
  function once, in the binary:

  ```rust
  #[unsafe(no_mangle)]
  unsafe extern "Rust" fn __getrandom_v03_custom(
      dest: *mut u8,
      len: usize,
  ) -> Result<(), getrandom::Error> {
      // SAFETY: getrandom passes `len` writable bytes, which may be
      // uninitialized, so they are zeroed before becoming a slice.
      let buf = unsafe {
          core::ptr::write_bytes(dest, 0, len);
          core::slice::from_raw_parts_mut(dest, len)
      };
      fill_from_port(buf)
  }

  // The application's CSPRNG, which must fill all of `buf` or fail.
  fn fill_from_port(buf: &mut [u8]) -> Result<(), getrandom::Error> {
      unimplemented!("fill {} bytes from the host", buf.len())
  }
  ```

  A build that sets the cfg without defining the function fails to link.

Keys can also come from bytes the application supplies, with no draw at
all, through constructors such as `ed25519::KeyPair::from_seed`,
`ml_dsa::KeyPair::from_seed`, `kem::DecapsulationKey::from_seed` (ML-KEM
and X-Wing), `hpke::PrivateKey::derive`,
`agreement::PrivateKey::from_scalar`, and
`ecdsa::KeyPair::from_scalar_and_public_key`. The other calls that need
fresh randomness, such as signing with ECDSA, ML-DSA, or RSA-PSS,
encapsulating with ML-KEM or X-Wing, or sealing with a random nonce, still draw
through getrandom: none has a variant taking the nonce or salt from the
caller, since a reused or biased ECDSA nonce leaks the key.
