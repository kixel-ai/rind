# [XL] Prove incremental AES-GCM sealing on armv7 and portable

## Goal

Prove that `aead::Sealer` produces the one-shot AES-GCM ciphertext and tag
for every partition on armv7 and both portable widths.

## Plan

Decided 2026-12-14 (afk, /quest-afk): instantiate the shared incremental
proof here so the hot tiers can land in m2 ahead of the cold tiers.

The shared proof now covers every x86_64 and aarch64 tier.

Compose the quote-checked API and partial-block invariant with each tier's
CTR and GHASH proofs. Keep cumulative lengths independent of slice size
on 32-bit targets. Pin the API axioms and extend the proof ledger and
sealer benchmark coverage.

## Required

- [Portable AES](/quest/m3/verified/aes-portable.md) - both portable widths and, transitively, armv7's portable CTR
