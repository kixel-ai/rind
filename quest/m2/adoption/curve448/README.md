# rind offers X448 and Ed448

## Goal

Projects that need Curve448 can run on rind: X448 key agreement (RFC 7748), HPKE's DHKEM(X448, HKDF-SHA512), and Ed448 signatures (RFC 8032), with RFC 8410 PKCS#8 and SPKI encodings.

Non-goals, until a consumer asks: Ed448ph, Ed448 contexts other than the empty one, rind-openmls's X448 and Ed448 ciphersuites (openmls_rust_crypto lacks them, and an adapter offers only its upstream's API), and decaf448.

## Plan

Decided with the maintainer on 2026-12-08 (`/quest-plan`): ✅ plan both in m2's adoption epic (rejected: m4's building blocks, m3 until the requester commits, drop). A prospective adopter named Ed448 and X448 as blockers, and this epic holds what rind lacks for adoption beyond MoQ.

- aws-lc-rs has neither algorithm, so each leaf follows `AGENTS.md`'s rule for algorithms it lacks: Wycheproof (`x448_test.json`, `ed448_test.json`), the RFCs' vectors, and differential tests against RustCrypto's `ed448-goldilocks`, which shares no code with rind's path.
- The field arithmetic is shared: [x448](/quest/m2/adoption/curve448/x448.md) builds it and [ed448](/quest/m2/adoption/curve448/ed448.md) reuses it.
