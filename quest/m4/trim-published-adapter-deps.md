# [S] Trim published adapter dependencies across rind adapters

## Goal

Remove unnecessary dependencies from published `rind-*` adapter crates without changing any public API or diverging from upstream provider behavior: delete `pkcs1` from `rind-jsonwebtoken`, delete `once_cell` from `rind-aws-lc-rs`, and remove the duplicate `untrusted` dev-dependency from `rind-ring`.

Non-goals: adding public RSA component accessors on `rind::rsa::PublicKey`; switching `rind-object-store` from `object_store/gcp-base` to `cloud-base` (`object_store` 0.14.2/0.14.3 gates `client::crypto` / `CryptoProvider` on `aws-base`/`aws-core`/`gcp-base`/`azure-base`, not `cloud-base`); dropping `x509-cert` or `pem-rfc7468` from `rind-dimpl` (`dimpl 0.9`'s own providers validate full X.509 certificates with `x509_cert::Certificate::from_der` and decode PEM with `pem-rfc7468`, and `dimpl/_crypto-common` pulls `x509-cert`, `der`, and `pem-rfc7468` transitively until `dimpl 0.10.0` releases via [algesten/dimpl#209](https://github.com/algesten/dimpl/pull/209), tracked in `UPSTREAM.md`); or removing `crabgrind` (covered by [delete-crabgrind](/quest/m2/delete-crabgrind.md)).

## Plan

Decided 2026-12-25 (maintainer, `/quest-plan` dependency audit; refined in review):
- ✅ Keep `rind`'s public API unchanged and add a ~35-line panic-free PKCS#1 `RSAPublicKey` DER reader inside `rind-jsonwebtoken` to delete `pkcs1` (rejected: exposing `PublicKey::to_components()` on `rind::rsa::PublicKey`).
- ✅ Keep `rind-object-store` on `object_store/gcp-base` and `rind-dimpl` on `x509-cert`/`pem-rfc7468` (verified in review: `object_store` 0.14.2/0.14.3 does not export `CryptoProvider` under `cloud-base`, and `rind-dimpl` must match `dimpl`'s full `x509_cert::Certificate::from_der` validation while `dimpl/_crypto-common` pulls `x509-cert`, `der`, and `pem-rfc7468` transitively anyway).

Implementation:

1. **`rind-jsonwebtoken` — delete `pkcs1`**:
   - Replace `pkcs1::RsaPublicKeyRef::from_der(der)` (`rind-jsonwebtoken/src/lib.rs:281-282`) with a ~35-line panic-free DER reader extracting `(modulus, exponent)` from PKCS#1 `RSAPublicKey` (matching `rind-aws-lc-rs/src/der.rs` and preserving strict minimal-DER and positive-integer checks).
   - Remove `pkcs1` from `rind-jsonwebtoken/Cargo.toml` and verify existing JWT RSA tests + hostile malformed-DER tests.
2. **`rind-aws-lc-rs` — delete `once_cell`**:
   - Replace `once_cell::race::OnceBox` in the two 4-slot OAEP caches (`rind-aws-lc-rs/src/rsa.rs:826,901`) with a ~25-line `#![no_std]` + `alloc` `AtomicPtr` lazy box (`Acquire`/`Release` CAS, dropping losing allocations, and freeing/zeroing on `Drop`).
   - Remove `once_cell` from `rind-aws-lc-rs/Cargo.toml` and verify under `just ci` and `just miri`.
3. **`rind-ring` — drop redundant `untrusted` dev-dep**:
   - Remove the duplicate `untrusted` line in `[dev-dependencies]` (`rind-ring/Cargo.toml:70`, already a regular dependency).
4. **Verify**:
   - Run `cargo deny check`, `just ci`, `just powerset`, and `just wasm`.

## Related

- [Delete crabgrind and use internal Valgrind client requests](/quest/m2/delete-crabgrind.md) - removes `crabgrind` from all 8 adapters
- [Trim and deduplicate workspace dev, bench, and test dependencies](/quest/m4/trim-workspace-dev-and-bench-deps.md) - trims adapter dev-dependencies (`proptest`, `x509-parser`)
- [algesten/dimpl#209](https://github.com/algesten/dimpl/pull/209) - upstream PR enabling `rind-dimpl` to drop `dimpl/_crypto-common` in `dimpl 0.10.0`
