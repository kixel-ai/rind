# [M] HPKE (including post-quantum KEMs) is proven

## Goal

`rind::hpke` (RFC 9180 base mode and secret export over X25519, P-256, P-384, and P-521, plus `draft-ietf-hpke-pq`'s ML-KEM-512, ML-KEM-768, ML-KEM-1024, and MLKEM768-X25519/X-Wing, with HKDF-SHA256/384/512 and AES-128/256-GCM or ChaCha20-Poly1305) earns `benchmarks/verified.toml`'s strict `✓` in Lean via Aeneas on x86_64 and aarch64, composing directly on top of rind's proven KEM/ECDH, HKDF, and AEAD theorems without waiting on RSA proofs.

## Plan

Decided 2026-12-11 (maintainer, `/quest-plan`): ✅ split HPKE out of `protocols-hpke-blind-rsa.md` into `m1` so TLS ECH and post-quantum HPKE proofs are not blocked behind RSA signing and aarch64 RSA proofs (rejected: keeping HPKE bundled with Blind RSA; deferring cold-tier PQ proofs).

Decided 2026-12-13 (afk, `/quest-afk`): ✅ Translate setup separately and bind each concrete HPKE key variant to the existing `KemModel` through quote-checked dispatch. Keep the algorithm and key representation explicit. Alternatives were to model generic key storage by hand or wait for Aeneas function-pointer and `Plain` support.

[#1827](https://github.com/kixel-ai/rind/pull/1827) proved the key schedule and exporter (`proofs/Rind/X86_64/Hpke.lean`) and checked RFC 9180 A.1.1 (`Rind/HpkeSpecTest.lean`).

- Prove `SetupBaseS` and `SetupBaseR` (including KEM encapsulation, decapsulation and `DeriveKeyPair`), key parsing and serialization, and export-only setup. Prove one-message seal and open by composing setup with the existing context operations. There are no single-shot APIs.
- Compose with `X25519.lean`, `P256.lean` and `P256Agree.lean`, `P384.lean` and `P384Keygen.lean`, `P521.lean` and `P521Keygen.lean`, `Hkdf.lean`, `AesGcmApi.lean`, `ChaCha20Poly1305Api.lean`, `MlKemApi.lean`, and `XWingApi.lean`. Include agreement scalar encoding and public-key parsing through `EcdsaPublicKey.lean`. Refuse hybrid recipient keys while allowing compressed and hybrid encapsulations, hashing the original encapsulation bytes.
- Prove sender and recipient export, context seal/open, sequence exhaustion and nonce XOR, and PQ labeled SHAKE256 derivation. Check the executable specs against RFC 9180, Wycheproof HPKE and draft-ietf-hpke-pq Appendix A. Discharge ChaCha20-Poly1305’s `Seals` and `Opens` on aarch64 and keep them explicit on x86_64 until [OnePass](https://github.com/kixel-ai/rind/pull/1942) closes.
- Pin the remaining top-level HPKE theorems in `proofs/Rind/{X86_64,Aarch64}/Axioms.lean`, document all proven suites in `proofs/README.md`, and add composite `benchmarks/verified.toml` entries using `needs` for the four existing `admin/bench-report` HPKE rows (X25519 sender and recipient setup, AES-128-GCM seal and open) and any registered PQ HPKE rows.

## Waiting

- Maintainer: How should the DHKEM derivation loop be proved? Aeneas rejects its early return. Isolating the algorithm from `&self` and then moving candidate expansion and masking into a helper both failed at the borrow join with `InterpJoinCore.Distinct`. The original loop is unchanged.
  - Run `/quest-advice` on the loop and keep the dispatch model narrow (Recommended)
  - Patch Aeneas to translate the borrow join
  - Model the bounded loop by hand and quote-check it, expanding the proof boundary
