# [M] Dispatch rind::hpke KEMs through fn-pointer Ops tables for dead-code stripping

## Goal

`rind::hpke` dispatches KEM key generation, derivation, parsing, serialization, encapsulation, and decapsulation through function-pointer `Ops` tables stored on `&'static hpke::Kem` and key values (matching `aead`, `agreement`, and `ecdsa`), rather than matching on `KemKind` directly. A release binary naming only `hpke::DHKEM_X25519_HKDF_SHA256` links none of ML-KEM-512, ML-KEM-768, ML-KEM-1024, X-Wing, P-256, P-384, P-521, or SHAKE256, while preserving the `&'static Kem` public API and keeping all HPKE Lean proofs green.

Non-goals: changing `rind::hpke`'s public API to type-parameterized suites, or modifying `rind-rustls`'s dynamic ECH suite selection.

## Plan

Decided 2026-12-12 (maintainer, `/quest-plan`): ✅ keep `&'static Kem` for dynamic TLS/ECH dispatch and switch `hpke` internals to fn-pointer `Ops` tables after [PR #1827](https://github.com/kixel-ai/rind/pull/1827) lands (rejected: making `hpke` types generic over KEM/suite types; accepting `hpke` linking every KEM).

[#1827](https://github.com/kixel-ai/rind/pull/1827) has merged, and its theorems start below the `KemKind` dispatch.

Decided 2026-12-13 (maintainer, [#1886](https://github.com/kixel-ai/rind/pull/1886)): ✅ land this dispatch before [m1/hpke](/quest/m1/hpke.md)'s remaining setup proofs, so they are proven once against the `Ops` tables (rejected: the 2026-12-12 order, proofs first, which existed only to avoid conflicting with #1827).

- In `rind/src/high/hpke.rs`:
  - Replace `KemKind` match dispatch in `PrivateKey::{generate, derive, from_bytes, to_bytes, decapsulate}` and `PublicKey::{new, encapsulate, as_ref}` with function pointers on `hpke::Kem` and `ZeroableRef<Ops>` inside `Decap`/`Encap` (matching `rind/src/high/agreement.rs` and `rind/src/aead.rs` so no shared function names any other KEM's code, while preserving `Zeroable` and whole-value drop zeroing).
  - Verify `Debug` and `Drop::free` also avoid pulling unused KEM code into the binary (using an ID or fn pointer in `Ops`).
- Measure symbol sizes (`nm --defined-only -S -C` with `CARGO_PROFILE_RELEASE_CODEGEN_UNITS=1`) on a minimal release binary using only `DHKEM_X25519_HKDF_SHA256` before and after, confirming ML-KEM, X-Wing, NIST curves, and SHAKE256 symbols drop out.
- Keep the HPKE Lean proofs from [#1827](https://github.com/kixel-ai/rind/pull/1827) green and verify with `admin/prove lean`, `admin/ctgrind`, `tests/zeroing.rs`, and `just ci`.
