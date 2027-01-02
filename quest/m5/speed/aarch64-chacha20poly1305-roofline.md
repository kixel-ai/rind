# [M] Measure and improve AArch64 ChaCha20-Poly1305 on Neoverse V3 and Apple M5 Pro

## Goal

Close measured gaps in the existing one-pass AArch64 ChaCha20-Poly1305 kernels without regressing short packets. Report each host's combined cycle floor, limiting resource and public API result. Keep the existing path where no proven win survives measurement.

## Plan

Decided 2027-01-01 (Maintainer, `/quest-plan` root-causes & physics-limits audit) ✅ pursue the NEON/SVE2 and Poly1305 hardware limits beyond a lead over aws-lc-rs. The [16 KB seal rows](/docs/benchmarks.md) record 9.23 µs on Neoverse V3 (`azure-arm`) and 5.13 µs on Apple M5 Pro (`mini`). [Dispatch](/rind/src/low/aarch64/chacha20poly1305.rs) already uses VG's SVE2 seal/open on supported CPUs and NEON for bulk elsewhere. [ALGORITHMS.md](/ALGORITHMS.md) documents the existing SVE2 `xar` rotations and short-message choices.

[RFC 8439 §§2.1–2.3](https://www.rfc-editor.org/rfc/rfc8439#section-2.3) specifies 20 × 4 quarter-rounds per 64 B, each with four adds and four XOR/rotate pairs. A four-block mapping with one add and one combined XOR/rotate per pair would require `80 × 8 = 640` round instructions per 256 B. Count the actual sequences, including separate NEON shifts or shuffles, before using a rate. Vector lengths, effective issue rates and combined AEAD floors are unknown until measured.

1. Identify the selected release loops, active lane counts and dependency chains. Measure independent and mixed add, rotate, multiply and load/store rates with `perf` on Linux and Instruments CPU Counters on macOS. Record core type and counter availability. Model shared execution resources and dependencies including Poly1305, feed-forward, spills, wipes and tails per the [epic](/quest/m5/speed/README.md). Compare with seal and open at 1350 B and 16 KB.
2. Read the [ArmPilot pilot](/quest/m0/proof-speed/direct-armpilot-vg-pilot.md) result before changing assembly. It owns standalone NEON ChaCha20 and the proof approach. On a go, reuse its helpers and proofs for the AEAD schedule. On a no-go, keep its boundary and limit changes to optimizations provable on the retained foundations. Do not repeat the pilot or assume it covers SVE2.
3. Test interleaving independent ChaCha20 work with Poly1305 accumulation only where Step 1 identifies stalls. Require direct Lean proofs on Sail/ArmPilot for new assembly, including each SVE2 form used. Leave unsupported paths unchanged. Verify RFC 8439, Wycheproof and differential tests, `just prove-bytes`, `admin/apple-bytes check`, `just prove lean --changed`, applicable constant-time checks and `just ci`.
4. Record cycles/byte, GB/s and remaining headroom from at least five alternating paired `swole` runs per host for repeatability at 32 B, 1350 B, 16 KB and `rustls-bulk`.

## Hosts

- linux - profile Neoverse V3 and replay Lean proofs
- aarch64 - benchmark both Arm targets
- macos - profile Apple M5 Pro and verify Apple bytes

## Required

- [Spike proving a kept VG kernel directly on ArmPilot without VerifiedGarbage/](/quest/m0/proof-speed/direct-armpilot-vg-pilot.md) - supplies the NEON go/no-go and proof boundary

## Related

- [The hot tiers get the speedups nobody has taken yet](/quest/m5/speed/README.md) - measurement and proof requirements
- [Discharge VG's AArch64 ISA out of the TCB via ArmPilot Sail refinement](/quest/m1/foundations/armpilot-discharge-vg.md) - Sail ISA foundation
