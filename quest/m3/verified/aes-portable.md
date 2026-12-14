# [XL] Prove the portable backend's AES and AES-GCM

## Goal

Prove AES and AES-GCM through the portable backend's exported APIs on both
32-bit and 64-bit targets. The [SSE2 proof](https://github.com/kixel-ai/rind/pull/1911)
and armv7 proofs cover shared routines on their targets. Neither covers
the portable backend's key types, dispatch or mode glue.

## Plan

- Translate the portable backend with Aeneas at each word width. Prove
  the 64-bit bitsliced word operations and layout, and reuse the armv7
  32-bit and x86_64 inverse-cipher arguments for the shared AES rounds.
- Reuse the integer GHASH fold with the word product for each width.
  Prove key setup, both block directions, CBC, CTR, key wrap, QUIC masks
  and GCM including custom IVs, truncated tags and failed opens.
- Apply the [composition rule](/quest/m2/verified/README.md#composition-rule)
  to the portable translation. Pin each API theorem's axioms and update
  the proof ledger and coverage for measured operations.
