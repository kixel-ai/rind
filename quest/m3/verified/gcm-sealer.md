# [XL] Prove incremental AES-GCM sealing on cold tiers

## Goal

Prove that `aead::Sealer` produces the one-shot AES-GCM ciphertext and tag
for every partition on armv7, both portable widths and the remaining
x86_64 and aarch64 tiers.

## Plan

Decided 2026-12-14 (afk, /quest-afk): instantiate the shared incremental
proof here so the hot tiers can land in m2 ahead of the cold tiers.

Compose the translated API and partial-block invariant with each tier's
CTR and GHASH proofs. Keep cumulative lengths independent of slice size
on 32-bit targets. Pin the API axioms and extend the proof ledger and
sealer benchmark coverage.

## Required

- [Hot-tier sealer](/quest/m2/verified/gcm-sealer.md) - shared invariant and API proofs
- [Portable AES](/quest/m3/verified/aes-portable.md) - both portable widths and, transitively, armv7's portable CTR
- [SSSE3](/quest/m3/verified/x86-no-aesni/ssse3.md) - x86_64 fallback
- [aarch64 without crypto](/quest/m3/verified/aarch64-no-crypto.md) - aarch64 fallback
