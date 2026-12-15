# [M] Measure RustCrypto's vectorized Poly1305 on AVX2 and NEON

## Goal

Determine whether RustCrypto's December Poly1305 changes improve the vectorized paths where rind still hashes separately from ChaCha20.

## Plan

Compare the improved [AVX2 backend](https://github.com/RustCrypto/universal-hashes/pull/361) and new [NEON backend](https://github.com/RustCrypto/universal-hashes/pull/362) against rind and aws-lc-rs, covering AAD, short buffers, and partial blocks. Keep the stitched AEAD paths in the measurements where they compete. Take a faster path only with a reduction bound, RFC 8439 and differential cases, ctgrind, and preservation of any applicable proof. Found in [the December 12 audit](https://github.com/kixel-ai/rind/pull/1882).
