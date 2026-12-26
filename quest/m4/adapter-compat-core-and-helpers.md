# [M] Consolidate shared ring/aws-lc-rs compat modules and adapter SPKI helpers without new published crates

## Goal

Eliminate duplicated `ring` 0.17 compatibility code between `rind-ring` and `rind-aws-lc-rs` and deduplicate the near-verbatim `EVP_parse_public_key` SPKI parser between `rind-dimpl/src/spki.rs` and `rind-aws-lc-rs/src/spki.rs` via one CI-verified Cargo-packaged shared adapter source tree — introducing zero new published crates.io packages and zero new public or `#[doc(hidden)]` items in `rind` — while preserving exact upstream API parity (`admin/adapter-api`), strict clippy panic-lint compliance on shared modules, offline `cargo package` builds, and keeping `rind-rcgen` and the two distinct adapter PEM parsers intact.

Non-goals: unifying `rind-rcgen/src/pem.rs` (`pem` 4.0.1 grammar, `admin/ctgrind.supp` frame names) with `rind-object-store/src/pem.rs` (`rustls-pki-types` grammar — incompatible upstream grammars that must stay separate to preserve `.claude/rules/adapters.md` parity), adding `EVP_parse_public_key`-tolerant SPKI helpers into `rind` itself (whose own `from_spki` intentionally refuses `SpecifiedECDomain` and trailing bytes), retiring `rind-rcgen` (actively used by `no-default-features` library consumers such as `kixel-ai/rattle2`), duplicating RSA 2047-bit floor or PKCS#1 `modulus()`/`exponent()` work already tracked in `/quest/m4/api-cleanup/rsa-hardening-and-components.md`, duplicating vendored test replacement tracked in `/quest/m4/test-diet/replace-vendored-adapter-suites.md`, or publishing a new `rind-ring-compat` crate to crates.io.

## Plan

Decided 2026-12-26 (maintainer, `/quest-plan` clean-room architecture + review):
- ✅ Drop PEM grammar unification (keeping `rind-rcgen/src/pem.rs` and `rind-object-store/src/pem.rs` separate for exact upstream parity) and consolidate both the duplicated `spki.rs` (`rind-dimpl` + `rind-aws-lc-rs`) and shared `ring` 0.17 compat modules (`rind-ring` + `rind-aws-lc-rs`) via CI-verified Cargo-packaged shared adapter sources — introducing zero new published crates.io packages, zero new items in `rind`, and keeping `rind-rcgen` intact (rejected: unifying `rcgen`/`object-store` PEM parsers; exposing `spki.rs` inside `rind`; publishing a lockstep `rind-ring-compat` crate; leaving `rind-ring` and `rind-aws-lc-rs` duplicated; retiring `rind-rcgen`).

Implementation guidance:
1. **Deduplicate `spki.rs` across `rind-dimpl` and `rind-aws-lc-rs`:**
   - Unify `rind-dimpl/src/spki.rs` and `rind-aws-lc-rs/src/spki.rs` into one shared `EVP_parse_public_key` SPKI module (`Spki`, `Curve`, `ID_X25519`, `ID_EC_PUBLIC_KEY`, `PRIME_FIELD`, `named_by`, `specified_by`, `der`), keeping `rind`'s own strict `from_spki` untouched and keeping both `rind-rcgen/src/pem.rs` and `rind-object-store/src/pem.rs` separate.
   - Package identical copies inside `rind-dimpl` and `rind-aws-lc-rs` guarded by the CI byte-identity sync check below.
2. **Share common `ring` 0.17 compat modules between `rind-ring` and `rind-aws-lc-rs`:**
   - Identify the modules with identical or flavor-parameterized implementations across `rind-ring/src/` and `rind-aws-lc-rs/src/` (`aead`, `agreement`, `digest`, `hkdf`, `hmac`, `pbkdf2`, `pkcs8`, `rand`, `signature`, `io/der`, hex `Debug` helpers).
   - Factor shared implementations behind a small `Flavor` trait / const-generic policy (for `ring` vs `aws-lc-rs` error/panic/limit deltas), keeping every shared file compliant with `rind-aws-lc-rs`'s stricter clippy panic/indexing/arithmetic lints (`AGENTS.md`).
   - Package the shared source files cleanly inside both `rind-ring` and `rind-aws-lc-rs` (with a CI check verifying byte-identical packaged copies and offline `cargo package --no-verify` on every consuming adapter) so zero new crates.io packages or lockstep `=X.Y.Z` pins are needed.
3. **Verify:**
   - Run `admin/adapter-api` against every adapter, `just ci`, `just wasm`, `rind-tests/tests/zeroing.rs`, and `cargo package --no-verify` for `rind-ring`, `rind-aws-lc-rs`, and `rind-dimpl`.

## Related

- [Harden rind::rsa key floors, OID separation, component accessors, and OAEP plaintext zeroing](/quest/m4/api-cleanup/rsa-hardening-and-components.md) - retires duplicated PKCS#1 DER parsers and `< 2048` RSA guards first
- [Replace vendored upstream aws-lc-rs and ring test suites with differential API-parity suites](/quest/m4/test-diet/replace-vendored-adapter-suites.md) - complementary adapter test consolidation
- [kixel-ai/rind-patch#22](https://github.com/kixel-ai/rind-patch/issues/22) - companion cross-repo issue generating `rind-patch` shim manifests and drift metadata from `rind`'s adapter metadata
