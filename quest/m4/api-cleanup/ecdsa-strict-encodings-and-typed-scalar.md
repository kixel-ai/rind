# [M] Reject obsolete X9.62 hybrid EC points in native ECDSA and type KeyPair::from_scalar_and_public_key

## Goal

Eliminate obsolete ANSI X9.62 hybrid (`0x06`/`0x07`) point acceptance from `rind::ecdsa`'s default native API, make `(scalar, public_key)` swaps and wrong-length scalars uncompilable on `ecdsa::KeyPair::from_scalar_and_public_key`, and remove `x962Hybrid` from default ECDSA Lean proofs:

- Restrict `ecdsa::PublicKey::<S>::new`, `ecdsa::PublicKey::<S>::from_spki`, `ecdsa::KeyPair::<S>::from_pkcs8`, `ecdsa::KeyPair::<S>::from_sec1`, and `rind::KeyPair::from_pkcs8` to RFC 5480 / SEC 1 point encodings (uncompressed `0x04` and compressed `0x02`/`0x03`), rejecting obsolete ANSI X9.62 hybrid (`0x06`/`0x07`) points by default. Delete `rind-rustls/src/verify.rs:219`'s ad-hoc `!matches!(public_key.first(), Some(0x02..=0x04))` guard (keeping its regression test).
- Move `0x06`/`0x07` hybrid ECDSA point support strictly into `rind::ecdsa::legacy` (`public_key_from_x962<S>`, `public_key_from_spki_x962<S>`, `key_pair_from_pkcs8_x962<S>`, `key_pair_from_sec1_x962<S>`) and route every adapter whose `aws-lc-rs` upstream accepts hybrid EC keys (`rind-aws-lc-rs`, `rind-jsonwebtoken`, `rind-rcgen`, `rind-dimpl/src/sign.rs`, and `rind-rustls/src/sign.rs`) through `ecdsa::legacy` to preserve 100% upstream parity per `.claude/rules/adapters.md`.
- Change `ecdsa::KeyPair::<S>::from_scalar_and_public_key` from `(scalar: &[u8], public_key: &[u8])` to `(scalar: &S::ScalarBytes, public_key: &ecdsa::PublicKey<S>) -> Result<Self, Error>` (exposing `type ScalarBytes: AsRef<[u8]> + Copy` on `ecdsa::Scheme` and `ecdsa::Scalar<S>::as_bytes(&self) -> &S::ScalarBytes` if `Scalar` is typed, or `&[u8; N]`), making `(scalar, public_key)` swaps, wrong-length scalars, and cross-curve public keys compile-time errors.
- Remove `sec1::hybrid` / `rind.x86_64.x962Hybrid` from the default native `ecdsa::PublicKey<S>` and `ecdsa::KeyPair<S>` Lean theorems so standard hot-tier NIST ECDSA paths ground purely in audited HACL* (`Rind.HaclP256`) and AFP SEC 1 (`Rind.AfpSec1`), while retaining the existing hybrid Lean theorems on `ecdsa::legacy` (`AGENTS.md` requires keeping proofs on every shipped path; `x962Hybrid` still needs its signature in [crt-and-x962-hybrid](/quest/m1/foundations/crt-and-x962-hybrid.md) for those legacy proofs).

All workspace callers, adapters, tests, `docs/migrating/guide.md`, and ECDSA Lean proofs pass.

Non-goals: rejecting RFC 5480 compressed (`0x02`/`0x03`) ECDSA public keys in `rind::ecdsa` (X.509/PKIX and `rustls` certs use RFC 5480 compressed points; `rind-ring` retains its own `0x04`-only check for `ring 0.17` parity), removing `0x06`/`0x07` parity from any `aws-lc-rs`-backed adapter (`rind-aws-lc-rs`, `rind-jsonwebtoken`, `rind-rcgen`, `rind-dimpl`, `rind-rustls` key loading), or changing `agreement`/`hpke` (covered in parallel by [agreement-and-hpke-strict-encodings](/quest/m4/api-cleanup/agreement-and-hpke-strict-encodings.md)).

## Plan

Decided 2026-12-29 (afk, /quest-afk):
- ✅ Restrict native `ecdsa::{PublicKey, KeyPair}` and `rind::KeyPair::from_pkcs8` to RFC 5480 (`0x04` uncompressed + `0x02`/`0x03` compressed) and quarantine obsolete X9.62 `0x06`/`0x07` hybrid points in `rind::ecdsa::legacy` for all `aws-lc-rs`-parity adapters (`rind-aws-lc-rs`, `rind-jsonwebtoken`, `rind-rcgen`, `rind-dimpl`, `rind-rustls/src/sign.rs`) — closes non-canonical hybrid point acceptance on native `rind`, deletes `rind-rustls/src/verify.rs`'s manual first-byte guard, preserves full adapter parity, and decouples default native ECDSA Lean proofs from `x962Hybrid` while keeping legacy hybrid proofs intact (rejected: rejecting compressed `0x02`/`0x03` too, which breaks RFC 5480 X.509/PKIX callers and `rind-rustls`; breaking hybrid key parity in `rind-jsonwebtoken` or `rind-rcgen`; keeping `0x06`/`0x07` on the default native API).
- ✅ Type `ecdsa::KeyPair::<S>::from_scalar_and_public_key(&S::ScalarBytes, &ecdsa::PublicKey<S>)` — makes `(scalar, public_key)` swaps, wrong-length scalars, and cross-curve public keys compile-time errors (rejected: keeping raw `(&[u8], &[u8])`).
- ✅ Split ECDSA encoding tightening from agreement/HPKE tightening so this `[M]` quest unblocks immediately after `m1`'s [monomorphic-ecdsa](/quest/m1/foundations/monomorphic-ecdsa.md) without waiting for [monomorphic-agreement](/quest/m4/api-cleanup/monomorphic-agreement.md) (rejected: one `[L]` quest blocked on three prerequisites).

Implementation steps:

1. **Split RFC 5480 vs hybrid SEC 1 helpers (`rind/src/high/sec1.rs`, `rind/src/high/ecdsa.rs`, `rind/src/high/signature/ecdsa.rs`):**
   - Split `sec1::uncompressed` and `sec1::is_public_key` into RFC 5480 variants (`0x04`, `0x02`, `0x03` — rejecting `0x06`/`0x07` with `KeyFormatError::PointEncoding`) used by default `ecdsa::PublicKey<S>` (`new`, `from_spki`), `ecdsa::KeyPair<S>` (`from_pkcs8`, `from_sec1`), and `rind::KeyPair::from_pkcs8`, while keeping `sec1::hybrid` and hybrid matching strictly for `ecdsa::legacy` (and `agreement` until [agreement-and-hpke-strict-encodings](/quest/m4/api-cleanup/agreement-and-hpke-strict-encodings.md) lands).
   - Export `rind::ecdsa::legacy::{public_key_from_x962, public_key_from_spki_x962, key_pair_from_pkcs8_x962, key_pair_from_sec1_x962}` (taking `S: Scheme`) for hybrid-point adapter parity.
   - Expose `type ScalarBytes: AsRef<[u8]> + Copy` on `ecdsa::Scheme` (`[u8; 32]` for P-256, `[u8; 48]` for P-384, `[u8; 66]` for P-521) and update `ecdsa::KeyPair::<S>::from_scalar_and_public_key(scalar: &S::ScalarBytes, public_key: &ecdsa::PublicKey<S>) -> Result<Self, Error>`.
2. **Update callers, adapters, and tests:**
   - Remove the manual `!matches!(public_key.first(), Some(0x02..=0x04))` guard in `rind-rustls/src/verify.rs` while keeping its hybrid-rejection test.
   - Route all `aws-lc-rs`-parity adapters through `rind::ecdsa::legacy` so zero upstream parity tests break:
     - `rind-aws-lc-rs/src/signature.rs`: raw/SPKI public keys (`public_key_from_x962`, passing `&PublicKey<S>` to `from_scalar_and_public_key`) and PKCS#8/SEC1 private keys (`key_pair_from_{pkcs8,sec1}_x962`).
     - `rind-jsonwebtoken/src/lib.rs`: `DecodingKey::from_ec_der` (`lines 146-147`) via `public_key_from_x962` / `public_key_from_spki_x962` (keeping `rind-jsonwebtoken/README.md:32` and `tests/common/mod.rs:88` passing) and `EncodingKey::from_ec_der` / JWK PKCS#8 (`lines 106, 315`) via `key_pair_from_pkcs8_x962`.
     - `rind-rcgen/src/lib.rs`: typed ECDSA PKCS#8/SEC1 loaders (`lines 96, 117, 118, 391`) via `key_pair_from_{pkcs8,sec1}_x962` (keeping `rind-rcgen/tests/it/parity.rs:107-112` `loads_as_rcgen` passing), and in the `rind::KeyPair::from_pkcs8` fallback path (`line 381`) fall back to `ecdsa::legacy::key_pair_from_pkcs8_x962` across P-256/P-384/P-521 on `Err`.
     - `rind-dimpl/src/sign.rs`: keep `rind::KeyPair::from_pkcs8` (`line 47`) as the fast path with fallback to `ecdsa::legacy::key_pair_from_pkcs8_x962`, route SEC1 loading (`line 53`) through `key_pair_from_sec1_x962`, and route peer certificate verification (`line 193`) through `public_key_from_x962` (matching `dimpl`'s `aws-lc-rs` `UnparsedPublicKey::new(..).verify`), adding a hybrid peer-certificate verification parity test.
     - `rind-rustls/src/sign.rs`: route SEC1 loading (`line 49`) through `key_pair_from_sec1_x962` (matching `rustls`'s `aws-lc-rs` `EcdsaKeyPair::from_private_key_der`), keep `rind::KeyPair::from_pkcs8` (`line 75`) as the fast path with fallback to `ecdsa::legacy::key_pair_from_pkcs8_x962`, and add a hybrid SEC1 loading parity test.
   - Update `rind-ring/src/signature.rs` (keeping `ring 0.17`'s `0x04`-only check and passing `&S::ScalarBytes` + `&ecdsa::PublicKey<S>` to `from_scalar_and_public_key`), `rind-tests/`, `rind-bench/`, `fuzz/`, and `docs/migrating/guide.md`.
   - Add unit tests confirming native `ecdsa::PublicKey::{new, from_spki}`, `ecdsa::KeyPair::{from_pkcs8, from_sec1}`, and `rind::KeyPair::from_pkcs8` reject `0x06`/`0x07` with `KeyFormatError::PointEncoding` / `MismatchedSec1PublicKey`, plus a `compile_fail` doctest confirming swapping `(public_key, scalar)` or mixing P-256/P-384 fails to compile.
3. **Proofs & validation:**
   - Re-extract with Aeneas and update ECDSA Lean proofs (`P256Signature`, `P384Signature`, `P521Signature`, `EcdsaPublicKey`, `P256Hacl`, `NistAfp`, `KeyLoad`, `P521KeyLoad`) so default native ECDSA theorems no longer reference `x962Hybrid` and ground purely in `Rind.HaclP256` and `Rind.AfpSec1`, while preserving the existing hybrid theorems on the shipped `ecdsa::legacy` functions per `AGENTS.md`.
   - Verify with `just prove lean --changed`, `admin/ctgrind`, `rind-tests/tests/zeroing.rs`, and `just ci`.
   - Mark the PR as breaking (`feat!:`) per `docs/stability.md`.

## Hosts

- linux - Aeneas extraction, Lean proof checking, and `admin/ctgrind` run on Linux (`azure-x64` or `azure-arm`)

## Required

- [Monomorphic typed ECDSA API with compile-time digest hash matching](/quest/m1/foundations/monomorphic-ecdsa.md) - introduces monomorphic `ecdsa::PublicKey<S>`, `ecdsa::KeyPair<S>`, and `ecdsa::Scheme`

## Related

- [Restrict native agreement and HPKE peer keys to strict standard EC encodings](/quest/m4/api-cleanup/agreement-and-hpke-strict-encodings.md) - completes moving `0x06`/`0x07` hybrid points off default `agreement` and `hpke`
- [Maintainer signs CrtRelations and x962Hybrid](/quest/m1/foundations/crt-and-x962-hybrid.md) - decouples default native ECDSA proofs from `x962Hybrid`, while `x962Hybrid` still needs signing for the shipped `legacy` hybrid helpers
- [Remove public kem::Message and make fixed-length seed constructors infallible and swap-proof](/quest/m4/api-cleanup/infallible-typed-seeds-and-remove-kem-message.md) - sibling fixed-array + `&PublicKey` swap-proofing for `ed25519`, `ml_dsa`, and `kem`
