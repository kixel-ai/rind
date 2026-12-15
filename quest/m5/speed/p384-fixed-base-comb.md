# [M] Compare compact fixed-base P-384 tables

## Goal

Determine which fixed-base P-384 table offers the best key generation and signing speed on the x86_64 and aarch64 paths, measuring table size along with throughput.

## Plan

Compare [Graviola 0.4.6's multi-row affine table](https://github.com/ctz/graviola/pull/263) and [BoringSSL's signed-comb table and small-build path](https://github.com/google/boringssl/commit/46d3ca95) with rind's current generator multiplication and aws-lc-rs. Keep variable-point verification outside this change. Adopt a faster constant-time implementation only with a correctness argument for table construction and lookup, differential P-384 tests, ctgrind, and the affected Lean proof updates. Found in [the December 12 audit](https://github.com/kixel-ai/rind/pull/1882).
