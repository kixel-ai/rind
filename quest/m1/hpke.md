# [M] HPKE (including post-quantum KEMs) is proven

## Goal

`rind::hpke` (RFC 9180 base mode and secret export over X25519, P-256, P-384, and P-521, plus `draft-ietf-hpke-pq`'s ML-KEM-512, ML-KEM-768, ML-KEM-1024, and MLKEM768-X25519/X-Wing, with HKDF-SHA256/384/512 and AES-128/256-GCM or ChaCha20-Poly1305) earns `benchmarks/verified.toml`'s strict `✓` in Lean via Aeneas on x86_64 and aarch64, composing directly on top of rind's proven KEM/ECDH, HKDF, and AEAD theorems without waiting on RSA proofs.

## Plan

Decided 2026-12-11 (maintainer, `/quest-plan`): ✅ split HPKE out of `protocols-hpke-blind-rsa.md` into `m1` so TLS ECH and post-quantum HPKE proofs are not blocked behind RSA signing and aarch64 RSA proofs (rejected: keeping HPKE bundled with Blind RSA; deferring cold-tier PQ proofs).

Decided 2026-12-13 (afk, `/quest-afk`): ✅ Translate setup separately and bind each concrete HPKE key variant to the existing `KemModel` through quote-checked dispatch. Keep the algorithm and key representation explicit. Alternatives were to model generic key storage by hand or wait for Aeneas function-pointer and `Plain` support.

Decided 2026-12-13 (afk, `/quest-afk`): ✅ Follow `quest advise` and translate DHKEM rejection sampling with an owned candidate buffer and `find_map`. Reuse `rind.find_map_u8_spec` from `Rind.Iter` and the four scalar loaders. No Aeneas patch or quote-checked search model. Preserve `find_map_u8_spec` when reconciling [the protocol removals](https://github.com/kixel-ai/rind/pull/1958), which remove its previous VRF callers.

[#1827](https://github.com/kixel-ai/rind/pull/1827) proved the key schedule and exporter (`proofs/Rind/X86_64/Hpke.lean`) and checked RFC 9180 A.1.1 (`Rind/HpkeSpecTest.lean`).

- Prove `SetupBaseS` and `SetupBaseR` (including KEM encapsulation, decapsulation and `DeriveKeyPair`), key parsing and serialization, and export-only setup. Prove one-message seal and open by composing setup with the existing context operations. There are no single-shot APIs.
- Compose with `X25519.lean`, `P256.lean` and `P256Agree.lean`, `P384.lean` and `P384Keygen.lean`, `P521.lean` and `P521Keygen.lean`, `Hkdf.lean`, `AesGcmApi.lean`, `ChaCha20Poly1305Api.lean`, `MlKemApi.lean`, and `XWingApi.lean`. Include agreement scalar encoding and public-key parsing through `EcdsaPublicKey.lean`. Refuse hybrid recipient keys while allowing compressed and hybrid encapsulations, hashing the original encapsulation bytes.
- Prove sender and recipient export, context seal/open, sequence exhaustion and nonce XOR, and PQ labeled SHAKE256 derivation. Check the executable specs against RFC 9180, Wycheproof HPKE and draft-ietf-hpke-pq Appendix A. Discharge ChaCha20-Poly1305’s `Seals` and `Opens` on aarch64 and under `RunsSeal` and `RunsOpen` on x86_64.
- Pin the remaining top-level HPKE theorems in `proofs/Rind/{X86_64,Aarch64}/Axioms.lean`, document all proven suites in `proofs/README.md`, and add composite `benchmarks/verified.toml` entries using `needs` for the four existing `admin/bench-report` HPKE rows (X25519 sender and recipient setup, AES-128-GCM seal and open) and any registered PQ HPKE rows.

## Waiting

- Maintainer: How should the public HPKE constructors call the proven DHKEM and post-quantum operations in Lean? Aeneas rejects the function pointers in `Ops` with `Arrow types are not supported yet`. The existing setup dispatch model precedes the translated `DhKem::derive_dh` and cannot call it.
  - Translate the public wrappers in a family above Setup and quote-check only the table calls (Recommended) - keeps the wrapper control flow in Rust and reuses the translated derivation
  - Quote-check the public wrappers as well as the table calls - fewer translation families but a larger trusted model
  - Wait for [function-pointer support](/quest/m2/verified/aeneas-fn-pointers.md) - avoids another model but delays HPKE verification
