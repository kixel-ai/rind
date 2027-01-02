# [M] Measure and improve x86_64 ChaCha20-Poly1305 on Zen 5 and Granite Rapids

## Goal

Close measured gaps in the bulk AVX-512 IFMA seal and open paths on `fedora` and `azure-x64` without sacrificing 32 B or 1350 B latency. Report each host's combined limit, the bottleneck and measured gains or the evidence for retaining the current implementation.

## Plan

Decided 2027-01-01 (Maintainer, `/quest-plan` root-causes & physics-limits audit) ✅ pursue the vector and Poly1305 hardware limits beyond a lead over aws-lc-rs. [Reported 16 KB seals](/docs/benchmarks.md) take 2.85 µs on Zen 5 (OpenSSL 2.70 µs) and 4.52 µs on Granite Rapids. [Dispatch](/rind/src/low/x86_64/chacha20poly1305.rs) already selects VG's one-pass IFMA implementation at eligible lengths.

For the round core only, [RFC 8439 §§2.1–2.3](https://www.rfc-editor.org/rfc/rfc8439#section-2.3) gives 20 rounds × 4 quarter-rounds × 4 each of add, XOR and rotate. With 16 independent blocks in 32-bit ZMM lanes this is 320 of each instruction per 16 × 64 = 1,024 B. Verify the actual mapping in the release loop.

- **Zen 5**. uops.info measures independent ZMM [VPADDD](https://uops.info/html-instr/VPADDD_ZMM_ZMM_ZMM.html#ZEN5) and [VPXORD](https://uops.info/html-instr/VPXORD_ZMM_ZMM_ZMM.html#ZEN5) on FP0–3 at four per cycle and [VPROLD](https://uops.info/html-instr/VPROLD_ZMM_ZMM_I8.html#ZEN5) on FP0–1 at two. Rotates share the four pipes. The issue lower bound is `max(960/4, 320/2) = 240` cycles, or **0.234375 cycles/byte**. Dependencies, feed-forward, transposes, payload XOR, Poly1305 and memory traffic remain to be modeled.
- **Granite Rapids**. The ZMM port rates and round floor are unknown. Measure these independently. Both hosts' combined AEAD floors are unknown.

1. Measure throughput, latency and mixed issue for the three operations and `VPMADD52` forms. Measure cycles and available stall and port counters with `perf` for 1350 B and 16 KB in each direction. Relate the release instruction counts to the [epic's resource model](/quest/m5/speed/README.md). Include IFMA contention, key powers, spills, memory traffic and boundary costs. Compare OpenSSL under the same conditions on Zen 5.
2. Where the limiting resource leaves room, vary scheduling of independent ChaCha20 chains and Poly1305 accumulation in the stitched loop. Preserve wipes, MCDT handling and short-path dispatch. Prove any winner in Lean against RFC 8439 per the epic. Require grounded instruction semantics and preserve the ISA quest's quarantine for unsupported forms.
3. Use at least five alternating paired `swole` runs per host for repeatability at 32 B, 1350 B, 16 KB and `rustls-bulk`. Report cycles/byte, GB/s and remaining headroom. Run RFC 8439, Wycheproof and differential tests, `just prove-bytes`, `just prove lean --changed`, `admin/ct-binsec`, `admin/ct-sde`, `admin/ct-vartime` and `just ci`.

## Hosts

- linux - collect performance counters and replay proofs
- x86_64 - benchmark Zen 5 and Granite Rapids

## Required

- [Ground Lean's x86_64 ISA semantics against AeneasVerif/kraken](/quest/m1/foundations/x86-kraken-isa-refinement.md) - tracks EVEX and IFMA proof coverage

## Related

- [The hot tiers get the speedups nobody has taken yet](/quest/m5/speed/README.md) - measurement and proof requirements
