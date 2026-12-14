# x86_64 AES without AES hardware is proven

## Goal

Prove AES and GHASH through the exported APIs on every x86_64 CPU where
`HaveAesHardware::check()` returns `None`. This includes CPUs missing any one
of AES-NI, PCLMULQDQ, SSSE3, and SSE4.1. Keep the fastest implementation on
each tier. Earn the strict ✓ for each tier as its proofs land.

## Plan

[Decision recorded on the SSE2 PR](https://github.com/kixel-ai/rind/pull/1911)
(2026-12-12, maintainer, /quest-run): adopt quest advise's revisions
(split the Rust and assembly proofs by SSSE3, prove the actual word widths
and inverse cipher, share dispatch contracts across consumers, and check
assembly leakage and Mach-O layout). Rejected keeping both tiers in one PR,
treating Armv7's encryption proof as coverage of the inverse cipher, or
restricting coverage to Linux or only CPUs missing AES-NI.

Apply the [composition rule](/quest/m2/verified/README.md#composition-rule)
to key setup, encryption and decryption for all three key sizes, CTR, CBC,
KW/KWP, QUIC header protection, AES-GCM including custom IVs and truncated
tags, and HKDF and HPKE's use of them. Keep the dynamic and symbolic
constant-time checks on Rust. Update the proof ledger, axiom checks and
`benchmarks/verified.toml` for the actual measured operations (GCM seal/open
and QUIC masks, no standalone CBC, CTR or KW rows). Offering the proofs
upstream stays with [upstream reports](/quest/m5/upstream-reports.md).

[The SSE2 proof](https://github.com/kixel-ai/rind/pull/1911) covers CPUs
without SSSE3. The shared AES dispatch, GHASH padding and composed GCM
proofs take the selected cipher and hash contracts. The measured CBC and
GCM rewrites regressed, so the original loops use source-checked models.
