# [M] Measure parallel Keccak for ML-KEM sampling

## Goal

Determine whether parallel SHAKE states improve ML-KEM key generation and encapsulation on x86_64 and aarch64 paths that still sample with fewer lanes.

## Plan

Use [RustCrypto KEMs #464](https://github.com/RustCrypto/KEMs/pull/464) as a design reference. Identify paths that already use VG or parallel sampling and benchmark the remaining paths for all affected parameter sets against their current implementations and aws-lc-rs. Preserve the SampleNTT rejection semantics, byte-exact FIPS 203 results and existing proof contracts. Adopt the change only for measured wins, with ACVP, differential and constant-time checks. Found in [the December 12 audit](https://github.com/kixel-ai/rind/pull/1882).
