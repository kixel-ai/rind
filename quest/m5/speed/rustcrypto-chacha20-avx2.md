# [S] Measure six-block AVX2 ChaCha20

## Goal

Determine whether six-block batching improves rind's x86_64 ChaCha20 dispatch on AVX2 CPUs.

## Plan

[The December 12 audit](https://github.com/kixel-ai/rind/pull/1882) found [RustCrypto stream-ciphers #592](https://github.com/RustCrypto/stream-ciphers/pull/592). Compare its six-block schedule with the existing shorter AVX2 paths and VG's long-message path, including the transition lengths and aws-lc-rs. If a port wins, preserve the counter-exhaustion bounds, run RFC 8439 and differential tests and ctgrind, and carry over the ChaCha20 proof.
