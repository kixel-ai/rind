# [S] Lower the AVX-512 AES-GCM masked tail threshold off Zen 5 where it wins

## Goal

On AVX-512 CPUs other than Zen 5, such as Granite Rapids, AES-GCM messages of 81 to 255 bytes run `_cipher_avx512`'s
masked tail where it beats by-8, or `AVX512_ZEN5_MINIMUM_CIPHER_LEN`'s comment records where it loses.

## Plan

[kixel-ai/rind#1951](https://github.com/kixel-ai/rind/pull/1951) runs the masked tail from 81 bytes on Zen 5 only
(`zen5` in `GhashTableAvx512`), measured on a Ryzen AI 9 HX 470's Zen 5c cores, where it took 0.57-0.97x by-8's time.
[The 65-255 byte sweep](/benchmarks/x86-aes-gcm-short.md#vaes-from-65-through-255-bytes) timed the masked tail on a
Granite Rapids 6973P-C against the VAES kernels only, whose medians suggest it beats by-8 there too.
Every other AVX-512 CPU keeps by-8 below `AVX512_MINIMUM_CIPHER_LEN` (256). Repeat that PR's paired sweep on Granite
Rapids: block boundaries and their neighbours from 63 to 257 bytes, AAD of 0, 13, 16 and 32 bytes, all key sizes and
both directions, through `aead::Key`, alternating the two thresholds in one process. If it wins there, extend the lower
threshold (or moved crossover) in `cipher`'s guard only to the validated CPU family (or require representative
measurements across other affected AVX-512 families before dropping the `zen5` guard) and update `cipher_avx512_tier`
and the SDE trace to match.

Check against `AGENTS.md`'s published-row / narrow-length-bracket rule before taking a change; keep only measured wins
that preserve proofs without growing untrusted Lean LOC (refreshing `HUMAN_REVIEWED_FOUNDATIONS` CODEOWNERS hash-pins if
`AVX512_MINIMUM_CIPHER_LEN` or `AVX512_ZEN5_MINIMUM_CIPHER_LEN` sits in a `✓` dispatch closure), with Lean, SDE,
constant-time, and differential checks covering the new crossover.

## Waiting

- Maintainer (PC): run the paired 81-versus-256 sweep from kixel-ai/rind#1951's Measurements on a Granite Rapids (or other non-Zen 5 AVX-512) host and post the per-length ratios on this quest's PR, since the existing Granite Rapids sweep has no direct ratio against by-8

## Related

- [The short SSE sweep](https://github.com/kixel-ai/rind/pull/1865) - found the gap below 256 bytes on a Ryzen 9 9950X
