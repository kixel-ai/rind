# rind offers X448 and Ed448

## Goal

Projects that need Curve448 can run on rind: X448 key agreement (RFC 7748), HPKE's DHKEM(X448, HKDF-SHA512), and Ed448 signatures (RFC 8032), with RFC 8410 PKCS#8 and SPKI encodings.

Non-goals, until a consumer asks: Ed448ph, Ed448 contexts other than the empty one, rind-openmls's X448 and Ed448 ciphersuites (openmls_rust_crypto lacks them, and an adapter offers only its upstream's API), the Python package's `x448` and `ed448` modules, and decaf448.

## Plan

Decided with the maintainer on 2026-12-08 (`/quest-plan`): ✅ plan both in m2's adoption epic (rejected: m4's building blocks, m3 until someone commits to adopting, drop): users asked for both, and this epic holds what rind lacks for adoption beyond MoQ.

- aws-lc-rs has neither algorithm, so each leaf follows `AGENTS.md`'s rule for algorithms it lacks: Wycheproof, the RFCs' vectors, and a differential oracle that shares no code with rind's path. RustCrypto's `ed448-goldilocks` 0.9, its latest stable release, builds its field on fiat-crypto, which rind may also run, so the oracle is textbook Curve448 and Ed448 arithmetic over `num-bigint` in `rind/src/test/reference.rs`, as the NIST curves' is. `ed448-goldilocks` remains the benchmark comparison.
- `admin/sync-vectors` still needs Wycheproof's `ed448_test.json`. The FROST comment's "short of Ed448" stays true, since no FROST-Ed448 suite is planned.
- [Ed448](/quest/m4/adoption/curve448/ed448.md) reuses X448's `low::p448` field arithmetic.
- The adapters' exclusions in `rind-openmls/README.md` and `rind-python/cryptography/README.md` still apply.
