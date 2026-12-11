# [M] Wipe owned private-key encodings in Rust adapters

## Goal

Private-key import and export paths in `rind-rustls`, `rind-object-store`, `rind-dimpl`, and `rind-rcgen` wipe every owned PEM, base64, and DER private-key heap allocation before freeing it, on both success and error paths, matching rind's documented wiping contract (`README.md#wiping-keys`) and `rustls::crypto::aws_lc_rs`.

## Plan

Planned with the maintainer on 2026-12-11 (`/quest-plan`): ✅ fix all four adapters publicly in `m0` and add allocator-scanning zeroing tests covering success and error paths (rejected: private advisory forks; fixing only a subset of the four crates).

Affected paths verified on `main`:

- **`rind-rustls`** (`rind-rustls/src/lib.rs`): `KeyProvider::load_private_key` takes `key_der: PrivateKeyDer<'static>` by value, borrows `&key_der`, and drops it unwiped when the caller passed owned DER. Wrap `key_der` in `Zeroizing::new(key_der)` (matching `rustls::crypto::aws_lc_rs`), enabling `rustls-pki-types`'s `zeroize` feature if needed; static borrowed bytes remain untouched by `Zeroize`. Keep `no_std` compatibility (`zeroize` with `default-features = false`).
- **`rind-object-store`** (`rind-object-store/src/lib.rs`): `rsa_key_from_pem` calls `PrivateKeyDer::from_pem_slice(pem)` and drops the returned owned `PrivateKeyDer<'static>` unwiped on success, wrong key type, and invalid key errors. Wrap the decoded `PrivateKeyDer` in `Zeroizing::new(...)` (with `rustls-pki-types` `zeroize` enabled) so owned bytes are wiped on every exit path.
- **`rind-dimpl`** (`rind-dimpl/src/sign.rs`): `Keys::load_private_key`'s PEM fallback constructs an owned `Vec<u8>` in `relabel` (holding the full PEM body) and a second owned `Vec<u8>` in `parse_pem` (holding the decoded DER), dropping both unwiped on success and failure. Guard both allocations with `Zeroizing` (or eliminate the relabel copy if `parse_pem` can decode without cloning the body while keeping `admin/ctgrind.supp`'s `#[inline(never)]` frame intact). Verify `admin/ctgrind` still passes on `rind-dimpl`.
- **`rind-rcgen`** (`rind-rcgen/src/lib.rs`, `rind-rcgen/src/pem.rs`):
  - `from_pem`, `from_pkcs8_pem_and_sign_algo`, and `from_pem_and_sign_algo` call `pem::decode`, which allocates an intermediate `strip_whitespace` `String` and returns a plain `Vec<u8>` DER buffer that each constructor drops unwiped after copying into `Wiped`. Guard both allocations (and reuse the owned DER vector directly where possible so no redundant copy is made).
  - `pem::encode` allocates an intermediate `base64` `String` via `Base64::encode_string` when called from `KeyPair::serialize_pem` and drops it unwiped. Wipe the intermediate base64 buffer on private-key export (or encode into a `Zeroizing<String>`).
  - Keep `pem::decode`'s `#[inline(never)]` constant-time framing and verify `rind-rcgen`'s `ctgrind` test passes.

Verification:

- Extend `rind-rcgen/tests/zeroing.rs` to test the public PEM constructors (`from_pem`, `from_pkcs8_pem_and_sign_algo`, `from_pem_and_sign_algo`) on success and failure, plus `serialize_pem`, scanning for both raw DER and base64 secret needles.
- Add allocator-scanning zeroing integration test binaries (`tests/zeroing.rs`, standalone because `#[global_allocator]` cannot share `tests/it`) for `rind-rustls` (owned `PrivateKeyDer`), `rind-object-store` (PEM import, valid and invalid), and `rind-dimpl` (PEM import, valid and invalid). Register any new test binaries if repo lints require it.
- Run `just ci` and `admin/ctgrind` on the affected crates.
