# [M] Restrict native agreement and HPKE peer keys to strict standard EC encodings

## Goal

Align `rind::agreement` and `rind::hpke`'s default point-encoding acceptance with modern wire standards (TLS 1.3 RFC 8446, RFC 9180 HPKE, RFC 5480), eliminate duplicated ad-hoc first-byte checks across callers, close `hpke`'s `PublicKey::new` vs `Recipient::new` encoding asymmetry, and remove `x962Hybrid` from default ECDH/HPKE Lean proofs:

- Restrict `agreement::PublicKey::<A>::new(bytes: &[u8])` to **uncompressed (`0x04`)** NIST points (and 32-byte X25519 keys), matching TLS 1.3, DTLS 1.3, RFC 9180, and `ring`, so protocol callers (`rind-rustls`, including hybrid PQ groups, `rind-ring`, and `rind::hpke`) no longer need manual `bytes.first() != Some(&0x04)` guards.
- Add explicit `impl<A: NistCurve> agreement::PublicKey<A>` support for compressed SEC 1 points (`from_compressed(bytes: &[u8]) -> Result<Self, Error>`, and keep `from_spki` accepting RFC 5480 uncompressed `0x04` and compressed `0x02`/`0x03`, rejecting `0x06`/`0x07` hybrid). Reject `0x06`/`0x07` hybrid embedded public keys in `agreement::PrivateKey::from_pkcs8` and `from_sec1`.
- Move obsolete ANSI X9.62 hybrid (`0x06`/`0x07`) point decoding strictly into `rind::agreement::legacy` (`public_key_from_x962<A: NistCurve>`, plus `private_key_from_{pkcs8,sec1}_x962<A: NistCurve>` for DER private keys carrying a hybrid public key) used by `rind-aws-lc-rs`, `rind-dimpl`, and `rind::hpke::legacy` for strict upstream parity per `.claude/rules/adapters.md`.
- Enforce strict RFC 9180 section 7.1.1 uncompressed-only (`0x04`) NIST DHKEM `enc` in `hpke::EncapsulatedKey::from_bytes` (matching `hpke::PublicKey::new` and deleting the ad-hoc `matches!(bytes.first(), Some(0x06 | 0x07))` guard in `rind/src/high/hpke.rs:354`), while exposing `rind::hpke::legacy::encapsulated_key_from_x962(kem: &'static Kem, bytes: &[u8]) -> Result<EncapsulatedKey, Error>` so `rind-rustls/src/hpke.rs:119` (`setup_opener`) preserves exact compressed/hybrid `enc` parity with `rustls`'s `aws-lc-rs` provider (`rind-rustls/tests/it/hpke.rs:130-134` and `fuzz/fuzzer/hpke.rs:139-146`).
- Remove `x962Hybrid` from default native `agreement::PublicKey<A>`, `agreement::PrivateKey<A>`, and `hpke::EncapsulatedKey::from_bytes` Lean theorems so standard hot-tier ECDH and HPKE paths ground purely in audited HACL* (`Rind.HaclP256`) and AFP SEC 1 (`Rind.AfpSec1`), while retaining the existing hybrid Lean theorems on `agreement::legacy` and `hpke::legacy` (`AGENTS.md` requires keeping proofs on every shipped path; `x962Hybrid` still needs its signature in [crt-and-x962-hybrid](/quest/m1/foundations/crt-and-x962-hybrid.md) for those legacy proofs).

All workspace callers, adapters, tests, `docs/migrating/guide.md`, and agreement/HPKE Lean proofs pass.

Non-goals: bloating [monomorphic-agreement](/quest/m4/api-cleanup/monomorphic-agreement.md) (`[L]`) into an `[XL]` quest by folding this in, weakening `rind-aws-lc-rs`, `rind-dimpl`, or `rind-rustls` upstream parity (all keep compressed/hybrid parity via `agreement::legacy` and `hpke::legacy`), or changing `rind::ecdsa` (covered in parallel by [ecdsa-strict-encodings-and-typed-scalar](/quest/m4/api-cleanup/ecdsa-strict-encodings-and-typed-scalar.md)).

## Plan

Decided 2026-12-29 (afk, /quest-afk):
- ✅ Make `agreement::PublicKey::<A>::new` uncompressed-only (`0x04`) for NIST curves, add explicit `NistCurve::from_compressed` (and RFC 5480 `from_spki`), quarantine `0x06`/`0x07` hybrid decoding in `rind::agreement::legacy`, and make `hpke::EncapsulatedKey::from_bytes` RFC 9180 uncompressed-only while routing `rind-rustls/src/hpke.rs` through `rind::hpke::legacy::encapsulated_key_from_x962` — deletes manual `0x04` guards across `rind-rustls` KX groups, `rind-ring`, and `hpke.rs:354`, closes the native `hpke::PublicKey::new` vs `EncapsulatedKey::from_bytes` asymmetry, preserves 100% `rind-rustls` HPKE parity (`rind-rustls/tests/it/hpke.rs:130-134`, `fuzz/fuzzer/hpke.rs:139-146`), and decouples default native ECDH/HPKE Lean proofs from `x962Hybrid` while keeping legacy hybrid proofs intact (rejected: keeping `PublicKey::new` permissive and maintaining duplicate `0x04` checks in every protocol caller; breaking `rind-rustls` HPKE parity with `aws-lc-rs`; folding into already-`[L]` `monomorphic-agreement.md`).

Implementation steps:

1. **Strict `agreement::PublicKey<A>` and `agreement::legacy` (`rind/src/high/agreement.rs`, `rind/src/lib.rs`):**
   - Restrict `agreement::PublicKey::<A>::new` for NIST curves to uncompressed `0x04` points (returning `KeyFormatError::PointEncoding` for `0x02`/`0x03`/`0x06`/`0x07`).
   - On `impl<A: NistCurve> PublicKey<A>`, add `pub fn from_compressed(bytes: &[u8]) -> Result<Self, Error>` (accepting `0x02`/`0x03` compressed points only) and make `from_spki` accept RFC 5480 uncompressed (`0x04`) or compressed (`0x02`/`0x03`) points while rejecting `0x06`/`0x07` hybrid points.
   - Update `agreement::PrivateKey::<A>::from_pkcs8` and `from_sec1` to reject `0x06`/`0x07` hybrid embedded public keys via the RFC 5480 `sec1` check.
   - Export `rind::agreement::legacy::{public_key_from_x962, private_key_from_pkcs8_x962, private_key_from_sec1_x962}` (bounded by `A: NistCurve`) for strict `rind-aws-lc-rs`, `rind-dimpl`, and `hpke::legacy` compatibility.
2. **Strict RFC 9180 `hpke` with `hpke::legacy` for `rind-rustls` parity (`rind/src/high/hpke.rs`, `rind/src/lib.rs`):**
   - Delete `DhKem::parse`'s manual `matches!(bytes.first(), Some(0x06 | 0x07))` check (now enforced automatically by `agreement::PublicKey::<A>::new`).
   - Make `hpke::EncapsulatedKey::from_bytes` parse NIST DHKEM `enc` with `agreement::PublicKey::<A>::new`, rejecting compressed (`0x02`/`0x03`) and hybrid (`0x06`/`0x07`) `enc` per RFC 9180 section 7.1.1.
   - Export `rind::hpke::legacy::encapsulated_key_from_x962(kem: &'static Kem, bytes: &[u8]) -> Result<EncapsulatedKey, Error>` parsing NIST DHKEM `enc` through `agreement::legacy::public_key_from_x962` while retaining the raw wire `bytes` so `kem_context` hashes `enc` as sent (matching `rustls`'s `aws-lc-rs` provider and [hpke-typing-and-must-use](/quest/m4/api-cleanup/hpke-typing-and-must-use.md)). Update `rind/src/high/hpke.rs:2288-2308` to test both strict rejection on `EncapsulatedKey::from_bytes` and compressed/hybrid acceptance on `hpke::legacy::encapsulated_key_from_x962`.
3. **Update adapters, fuzzers, tests, docs, and Lean proofs:**
   - Remove the manual `bytes.first() != Some(&0x04)` guards in `rind-rustls` KX groups (classical and hybrid PQ) and `rind-ring/src/agreement.rs`, keeping their regression tests asserting compressed (`0x02`/`0x03`) and hybrid (`0x06`/`0x07`) shares fail.
   - Route `rind-rustls/src/hpke.rs:119` through `rind::hpke::legacy::encapsulated_key_from_x962` so `rind-rustls/tests/it/hpke.rs:130-134` (`compressed_points`) passes unchanged, and update `fuzz/fuzzer/hpke.rs:139-146` to check `aws-lc-rs` parity via `hpke::legacy::encapsulated_key_from_x962` while also asserting `EncapsulatedKey::from_bytes` rejects non-`0x04` NIST points.
   - Route `rind-aws-lc-rs/src/agreement/engine.rs` and `rind-dimpl/src/kx.rs` through `rind::agreement::legacy` where their upstreams accept compressed or hybrid NIST shares, preserving exact upstream parity.
   - Update `rind-tests/` (`crosschecks_curves.rs`, `it/debug.rs`), `rind-bench/`, `fuzz/`, and `docs/migrating/guide.md`.
   - Re-extract with Aeneas and update agreement and HPKE Lean proofs so default native `agreement::PublicKey::new`, `agreement::PrivateKey::from_{pkcs8,sec1}`, and `hpke::EncapsulatedKey::from_bytes` theorems ground purely in `Rind.HaclP256` and `Rind.AfpSec1` without `x962Hybrid`, while preserving the existing hybrid theorems on the shipped `agreement::legacy` and `hpke::legacy` functions per `AGENTS.md`.
   - Verify with `just prove lean --changed`, `admin/ctgrind`, `rind-tests/tests/zeroing.rs`, and `just ci`.
   - Mark the PR as breaking (`feat!:`) per `docs/stability.md`.

## Hosts

- linux - Aeneas extraction, Lean proof checking, and `admin/ctgrind` run on Linux (`azure-x64` or `azure-arm`)

## Required

- [Monomorphic typed agreement API with cached parsed public keys](/quest/m4/api-cleanup/monomorphic-agreement.md) - introduces monomorphic `agreement::PublicKey<A>` and sealed `agreement::NistCurve`
- [Type HPKE encapsulated keys, add detached-tag HPKE methods, and enforce #[must_use] on signatures and secrets](/quest/m4/api-cleanup/hpke-typing-and-must-use.md) - introduces `hpke::EncapsulatedKey::from_bytes`

## Related

- [Reject obsolete X9.62 hybrid EC points in native ECDSA and type KeyPair::from_scalar_and_public_key](/quest/m4/api-cleanup/ecdsa-strict-encodings-and-typed-scalar.md) - sibling ECDSA hybrid-encoding removal
- [Maintainer signs CrtRelations and x962Hybrid](/quest/m1/foundations/crt-and-x962-hybrid.md) - decouples default native ECDH/HPKE proofs from `x962Hybrid`, while `x962Hybrid` still needs signing for the shipped `legacy` hybrid helpers
