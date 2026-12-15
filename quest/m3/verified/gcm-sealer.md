# [XL] Prove incremental AES-GCM sealing on armv7 and portable

## Goal

Prove that `aead::Sealer` produces the one-shot AES-GCM ciphertext and tag
for every partition on armv7 and both portable widths.

## Plan

Decided 2026-12-14 (afk, /quest-afk): instantiate the shared incremental
proof from x86_64 and aarch64 on the remaining targets.

Compose the translated API and partial-block invariant with each tier's
CTR and GHASH proofs. Keep cumulative lengths independent of slice size
on 32-bit targets. Pin the API axioms and extend the proof ledger and
sealer benchmark coverage.

## Required

- [Portable AES](/quest/m3/verified/aes-portable.md) - both portable widths and, transitively, armv7's portable CTR
