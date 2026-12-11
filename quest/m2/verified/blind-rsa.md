# [S] Blind RSA is proven

## Goal

Blind RSA (RFC 9474, all four RSABSSA-SHA384-PSS modes) earns `benchmarks/verified.toml`'s strict `✓` in Lean via Aeneas on x86_64 and aarch64, composing directly on top of rind's proven RSA and SHA-384 theorems.

## Plan

Decided 2026-12-11 (maintainer, `/quest-plan`): ✅ split HPKE (including post-quantum KEMs) out to [hpke](/quest/m1/hpke.md) so HPKE is not blocked behind RSA proofs, leaving Blind RSA here (rejected: keeping HPKE and Blind RSA bundled).

- **Blind RSA (`rind/src/high/blind_rsa.rs`)**:
  - Translate `high/blind_rsa.rs` through Aeneas to Lean and prove `Blind`, `BlindSign`, `Finalize`, and `Verify` (all four RSABSSA-SHA384-PSS modes, randomized and deterministic, PSS and PSSZero) against RFC 9474 over `RsaPublic.lean`, `RsaPrivate.lean`, `RsaPss.lean`, and `Sha512.lean`, including blinding-factor coprimality and unblinding inversion (`safegcd` / modular inverse).
- Pin top-level Blind RSA theorems in `proofs/Rind/{X86_64,Aarch64}/Axioms.lean`, document coverage in `proofs/README.md`, and add `benchmarks/verified.toml` entries for the existing `admin/bench-report` `blind-rsa2048-*` rows.

## Required

- [RSA signing, decryption, and key generation are proven](/quest/m1/rsa-sign.md) - proves the underlying x86_64 RSA private operation and PSS encoding that Blind RSA composes over
- [RSA verification and signing are proven end to end on aarch64](/quest/m1/rsa-aarch64-end-to-end.md) - instantiates `MontProducts` and `RsaPrivate` on aarch64 for Blind RSA's aarch64 `✓`

## Related

- [HPKE (including post-quantum KEMs) is proven](/quest/m1/hpke.md) - sibling protocol quest split out into `m1`
