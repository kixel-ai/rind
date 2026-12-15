# [M] Measure Graviola's faster scalar Poly1305

## Goal

Determine whether Graviola's updated block arithmetic is faster on rind's scalar Poly1305 paths. Use it and carry forward the RFC 8439 proof if it improves the affected CPUs and lengths.

## Plan

[Graviola's December change](https://github.com/ctz/graviola/commit/1ba36079) changes the scalar block arithmetic that rind originally took from Graviola in `rind/src/low/generic/poly1305.rs`. Compare the port against the current kernel and aws-lc-rs across the scalar dispatch ranges. If it earns the change, update the block invariant in Lean and run the existing Poly1305 differential tests and ctgrind. Found in [the December 12 audit](https://github.com/kixel-ai/rind/pull/1882).
