# [S] HPKE is proven

## Goal

HPKE (RFC 9180 over X25519, P-256, P-384, P-521, and post-quantum KEMs with HKDF and AES-GCM/ChaCha20-Poly1305) earns `benchmarks/verified.toml`'s strict `✓` in Lean via Aeneas on x86_64 and aarch64, composing directly on top of rind's already-proven primitives.

## Plan

Rescoped 2026-12-11 (maintainer, `/quest-plan`): ✅ drop Blind RSA from this quest because [remove-niche-protocols](/quest/m0/slim-down/remove-niche-protocols.md) removes `rind::blind_rsa` from `rind`, keeping HPKE (which `rind-rustls` uses for ECH) and removing the RSA `Required` blockers that only Blind RSA needed.

- **HPKE (`rind/src/high/hpke.rs`)**:
  - Translate `high/hpke.rs` through Aeneas to Lean and prove `LabeledExtract`, `LabeledExpand`, `KeySchedule`, `SetupBaseS`, `SetupBaseR`, `Context::seal`/`open`, `Context::export`, and single-shot `seal`/`open` against RFC 9180 (including sequence-number overflow refusal and nonce XOR calculation).
  - Compose with `X25519.lean`, `P256.lean`, `P384.lean`, `Hkdf.lean`, `AesGcmApi.lean`, and `ChaCha20Poly1305.lean` (and `P521.lean` for P-521, and `MlKem.lean` and `XWing.lean` for the post-quantum KEMs).
- Pin top-level HPKE theorems in `proofs/Rind/{X86_64,Aarch64}/Axioms.lean`, document all proven suites in `proofs/README.md`, and add `benchmarks/verified.toml` entries for the existing HPKE `admin/bench-report` `OPERATIONS` rows (register additional HPKE suite rows first if badging them).
