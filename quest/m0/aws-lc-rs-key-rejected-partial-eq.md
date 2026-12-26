# [S] Fix rind-aws-lc-rs KeyRejected PartialEq comparing internal rind reason

## Goal

`rind_aws_lc_rs::error::KeyRejected`'s `PartialEq` compares only `self.name` (the value `description_()` returns), matching upstream `aws_lc_rs::error::KeyRejected(&'static str)` so equality checks such as `err == KeyRejected::from(Unspecified)` and comparisons across different key-parsing paths agree with `aws-lc-rs`.

Non-goals: changing `KeyRejected::Display` (which intentionally prints rind's reason, as documented in `rind-aws-lc-rs/README.md`) or adding `Eq` (which upstream `aws-lc-rs` does not implement).

## Plan

Root cause: `rind-aws-lc-rs/src/error.rs:75-81` derives `PartialEq` over both `name: &'static str` and `rind: Option<rind::KeyRejected>`. Every parser path calling `.because(error)` (for example `rsa.rs:101,108,132,1138`, `rsa/engine.rs:28`, `signature.rs`, `pqdsa.rs`, `kem.rs`, `agreement/engine.rs`) populates `rind: Some(_)`, while `KeyRejected::from(Unspecified)` and rule-only constructors (`too_small()`, `wrong_algorithm()`, `invalid_encoding()`, etc.) leave `rind: None`. As a result, `err == KeyRejected::from(Unspecified)` or comparing two `KeyRejected` errors with the same `description_()` (such as 1024-bit vs 2047-bit RSA in `RsaKeyPair::from_pkcs8`) returns `false`, diverging from `aws-lc-rs-1.20.0/src/error.rs:117-118`.

Implementation steps:
1. In `rind-aws-lc-rs/src/error.rs`, remove `PartialEq` from `#[derive(Clone, Copy, Debug, PartialEq)]` on `KeyRejected` and add a manual `impl PartialEq for KeyRejected` comparing `self.name == other.name`.
2. Add unit and differential tests against `aws-lc-rs` asserting that `KeyRejected` values with identical `description_()` compare equal regardless of whether `.because(...)` attached an internal `rind::KeyRejected` (covering `KeyRejected::from(Unspecified)`, sub-2048-bit RSA keys via `RsaKeyPair::from_pkcs8`, and malformed ECDSA/Ed25519/PQDSA encodings), while distinct reason names remain unequal.
3. Verify with `just ci` and `admin/adapter-api`.
