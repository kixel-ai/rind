# [M] Measure and improve AArch64 bulk AES-GCM against its hardware roofline

## Goal

Find what limits AES-128/256-GCM seal and open on Neoverse V3 (`azure-arm`) and Apple M5 Pro (`mini`). Close measured gaps without regressing short packets or the four-block path. Report the limit and supporting measurements even if the existing schedule wins.

## Plan

Decided 2027-01-01 (Maintainer, `/quest-plan` root-causes & physics-limits audit) ✅ pursue the measured hardware ceiling beyond parity with aws-lc-rs. Prove any new owned assembly directly on Sail/ArmPilot.

[Reported 16 KB seal times](/docs/benchmarks.md) for AES-128 and AES-256 respectively are 3.59 and 4.23 µs on `azure-arm`, 1.38 and 1.59 µs on `mini`. Recheck dispatch on the measured revision. For bulk AES-128/256, [`stitched`](/rind/src/low/aarch64/aes_gcm.rs) selects the by-eight `s2n-bignum` `_alt` kernels when `PmullTable::eight_way` carries SHA3 support and the buffer ends below 2^63. Otherwise it selects by-four. Short records have a separate path. See [ALGORITHMS.md](/ALGORITHMS.md).

Count from the main-loop label through its back edge in the [128-bit seal](/rind/src/low/aarch64/aes128_gcm_enc_alt.rs), [128-bit open](/rind/src/low/aarch64/aes128_gcm_dec_alt.rs), [256-bit seal](/rind/src/low/aarch64/aes256_gcm_enc_alt.rs) and [256-bit open](/rind/src/low/aarch64/aes256_gcm_dec_alt.rs) sources. Per eight 16-byte blocks both directions already use 14 `PMULL`, 12 `PMULL2` and 20 `EOR3`. [FIPS 197, Table 3 and Algorithm 1](https://doi.org/10.6028/NIST.FIPS.197-upd1) gives 10 or 14 rounds with no final MixColumns. The loops issue 80 `AESE` and 72 `AESMC` for AES-128, 112 and 104 for AES-256. These are instruction counts. Fusion, issue rates and the combined cycles/byte floor are unknown on both hosts.

1. Measure independent streams and dependency chains of adjacent `AESE`/`AESMC` pairs, standalone `AESE`, `PMULL`/`PMULL2` and `EOR3`, then mixed streams and loads/stores. Use Linux `perf` and macOS Instruments CPU Counters respectively. Record core type, actual events available and any missing counters. For pair rate P and standalone rate A, the AES-128 issue bound in cycles/byte is at least `max(72/P, 8/A) / 128`, or `max(104/P, 8/A) / 128` for AES-256. Tighten for measured contention, dependencies, GHASH and traffic as in the [epic](/quest/m5/speed/README.md). Profile the selected loops, setup and tails at 1350 B and 16 KB against that bound.
2. Test changes only against an identified bottleneck, such as load ordering or reduction dependencies in the existing eight-way schedule. Compare with the existing path under identical glue before committing to owned assembly. Leave streaming integration to [GcmSealer](/quest/m5/speed/gcm-sealer-stitched-kernels.md).
3. For a winning kernel, prove the release words against AES and GHASH on Sail/ArmPilot, including the ABI, address bounds and constant time. Run Wycheproof and differential tests, `just prove-bytes`, `admin/apple-bytes check`, `just prove lean --changed`, the applicable constant-time checks and `just ci`.
4. Report cycles/byte, GB/s and remaining headroom for both key sizes and directions. Use at least five alternating paired `swole` runs per host for repeatability, including 32 B, 1350 B and 16 KB. Check the four-way path on a supporting host before changing it.

## Hosts

- linux - profile Neoverse V3 and replay Lean proofs
- aarch64 - benchmark both Arm targets
- macos - profile Apple M5 Pro and verify Apple bytes

## Related

- [The hot tiers get the speedups nobody has taken yet](/quest/m5/speed/README.md) - parent hardware-roofline epic
- [Route GcmSealer through the existing stitched VAES and AArch64 PMULL kernels](/quest/m5/speed/gcm-sealer-stitched-kernels.md) - streaming sealer integration
- [Discharge VG's AArch64 ISA out of the TCB via ArmPilot Sail refinement](/quest/m1/foundations/armpilot-discharge-vg.md) - Sail ISA foundation
