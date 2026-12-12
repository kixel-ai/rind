# [M] HPKE (including post-quantum KEMs) is proven

## Goal

`rind::hpke` (RFC 9180 base mode and secret export over X25519, P-256, P-384, and P-521, plus `draft-ietf-hpke-pq`'s ML-KEM-512, ML-KEM-768, ML-KEM-1024, and MLKEM768-X25519/X-Wing, with HKDF-SHA256/384/512 and AES-128/256-GCM or ChaCha20-Poly1305) earns `benchmarks/verified.toml`'s strict `✓` in Lean via Aeneas on x86_64 and aarch64, composing directly on top of rind's proven KEM/ECDH, HKDF, and AEAD theorems without waiting on RSA proofs.

## Plan

Decided 2026-12-11 (maintainer, `/quest-plan`): ✅ split HPKE out of `protocols-hpke-blind-rsa.md` into `m1` so TLS ECH and post-quantum HPKE proofs are not blocked behind RSA signing and aarch64 RSA proofs (rejected: keeping HPKE bundled with Blind RSA; deferring cold-tier PQ proofs).

- Done: `admin/prove` translates `high::hpke`'s key schedule in the second (HKDF) pass, and `proofs/Rind/X86_64/Hpke.lean` proves `LabeledExtract`, `LabeledExpand`, DHKEM's `ExtractAndExpand` (`SharedSecret::dh`), base-mode `KeySchedule` (`schedule`, `Exporter::schedule`), and `Exporter::export` (`Context::export`) against `proofs/Rind/HpkeSpec.lean`, with RFC 9180 A.1.1 known-answer tests in `proofs/Rind/HpkeSpecTest.lean`. `schedule_spec` still assumes the AEAD model's `Key::new` accepts every key of its `key_len`; discharge that per AEAD from `AesGcmApi.lean` and `ChaCha20Poly1305.lean`.
- Prove `SetupBaseS`, `SetupBaseR` (composing the DHKEMs' encap/decap and `DeriveKeyPair`), `Context::seal`/`open` and `Sealing::step` (sequence-number overflow refusal, nonce XOR through `aead::Nonce::from_sequence`), and single-shot `seal`/`open` against RFC 9180 and `draft-ietf-hpke-pq`, including the PQ KEMs and SHAKE256 labeled derivation (`labeled_derive_seed`).
- Compose with `X25519.lean`, `P256.lean`, `P384.lean`, `Hkdf.lean`, `AesGcmApi.lean`, `ChaCha20Poly1305.lean`, `MlKemApi.lean`, and `XWing.lean` (and `P521.lean` for `DHKEM_P521_HKDF_SHA512`).
- Add executable Lean HPKE spec tests in `admin/spec-tests` against RFC 9180, Wycheproof HPKE, and `draft-ietf-hpke-pq` Appendix A vectors.
- The key-schedule theorems are pinned in `proofs/Rind/{X86_64,Aarch64}/Axioms.lean` and documented in `proofs/README.md`; pin and document the rest as they land. `admin/bench-report` has no HPKE rows yet, so `benchmarks/verified.toml` gets HPKE entries once rows are registered and the whole API is proven.

## Related

- [No ML-KEM proof of the verified-garbage glue assumes SampleNTT finishes](/quest/m1/tls-pq-proofs/mlkem-halts-glue.md) - removes the remaining `Halts` assumption from ML-KEM-768 VG fallback paths
- [X-Wing is proven on x86_64 and aarch64 with SHA3 instructions](/quest/m1/xwing-tiers.md) - completes the x86_64 and aarch64+SHA3 X-Wing `✓` rows that HPKE composes over
