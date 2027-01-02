# [M] Measure and improve VAES AES-GCM on Arrow Lake and Granite Rapids

## Goal

Find a single VAES-AVX2 schedule that closes the Arrow Lake E-core gap without slowing P-cores. Independently test how close Granite Rapids comes to its measured AVX-512 limit. Keep only proven public API wins. A thread can migrate between core types, so keep one hybrid schedule and avoid per-call core detection.

## Plan

Decided 2027-01-01 (Maintainer, `/quest-plan` root-causes & physics-limits audit) ✅ investigate the hybrid waiver with counters and optimize Granite Rapids against its own hardware ceiling. Leaving the waiver unexamined and selecting by core on each call were rejected.

[16 KB seal measurements](/docs/benchmarks.md) give 777 ns and 935 ns for AES-128 and AES-256 on `desktop` P-cores, 2.17 and 2.74 µs on E-cores versus 1.71 and 2.01 µs for aws-lc-rs there, and 922 ns and 1.07 µs on `azure-x64`. The [waiver](/benchmarks/gaps.toml) records the opposite effects of a six-block 128-bit loop on the two core types in [#1520](https://github.com/kixel-ai/rind/pull/1520). The cause and target-specific port rates remain unknown.

For a reference calculation, uops.info measures **Emerald Rapids** ZMM [VAESENC](https://uops.info/html-instr/VAESENC_ZMM_ZMM_ZMM.html#EMR) and [VAESENCLAST](https://uops.info/html-instr/VAESENCLAST_ZMM_ZMM_ZMM.html#EMR) at one per cycle on p0 and [VPCLMULQDQ](https://uops.info/html-instr/VPCLMULQDQ_ZMM_ZMM_ZMM_I8.html#EMR) at one per cycle on p5. Four 16-byte blocks per ZMM and [FIPS 197](https://doi.org/10.6028/NIST.FIPS.197-upd1) Table 3 yield AES-only issue bounds of `(9 + 1)/64 = 0.15625` and `(13 + 1)/64 = 0.21875` cycles/byte on that reference. Independent GHASH can overlap. Granite Rapids has an unknown combined floor. Never transfer those rates to it or to Arrow Lake.

1. Measure reciprocal throughput and latency for VAES rounds and carryless multiplies separately and in mixed loops on `azure-x64` (ZMM) and pinned `desktop` Lion Cove and Skymont cores (YMM and XMM). For N rounds and B bytes per vector, bound AES issue by `((N-1)/round_rate + 1/last_rate)/B` for a common serial issue resource. Model any additional parallel issue from the measured mix. Count GHASH instructions per batch, include shuffles, load/store traffic and dependencies, and derive each combined bound using the [epic](/quest/m5/speed/README.md). Use `perf` cycles, available port and stall counters and disassembly for both directions and key sizes at 1350 B and 16 KB. Report missing events explicitly.
2. Compare the existing VAES-AVX2 loop and the prior 128-bit control under matching glue. Test unroll depth and GHASH ordering where counters implicate register pressure or shared ports. Separately tune the existing Granite Rapids schedule only where the model shows headroom. Coordinate with the [AVX-512 assembly quest](/quest/m1/foundations/simd-to-asm/x86-aes-gcm-avx512.md) on wrappers and proofs. Require audited semantics for every form used, including VAES and VPCLMULQDQ. Keep unsupported forms out of shipped changes.
3. Run at least five alternating paired `swole` trials for repeatability on both `desktop` core types, `azure-x64`, `fedora` and `nixos`. Include short packets and all waived AEAD and `rustls-bulk` rows. Aim for E-core time ≤1.05× aws-lc-rs with no P-core regression. Remove only resolved rows per the report gate. If the target is missed, record the tested schedules, remaining gaps and resource evidence in the waiver. Limit conclusions to measured candidates. Report the Granite Rapids result separately.
4. Prove winning release schedules in Lean per the epic, run Wycheproof and differential AEAD tests, `just prove-bytes`, `just prove lean --changed`, `admin/ct-sde`, `admin/ctgrind`, `admin/ct-vartime` and `just ci`.

## Hosts

- linux - runs `perf`, `swole`, `prove-bytes`, `ct-sde`, and Lean proofs
- x86_64 - profiles Arrow Lake P/E cores (`desktop`), Granite Rapids (`azure-x64`), and Zen 5 (`fedora`)

## Required

- [Ground Lean's x86_64 ISA semantics against AeneasVerif/kraken](/quest/m1/foundations/x86-kraken-isa-refinement.md) - tracks grounding and quarantine of VAES and VPCLMULQDQ forms

## Related

- [The hot tiers get the speedups nobody has taken yet](/quest/m5/speed/README.md) - parent hardware-roofline epic
- [Replace x86_64 AVX-512 AES-GCM, VAES wrappers, and GHASH intrinsics with assembly](/quest/m1/foundations/simd-to-asm/x86-aes-gcm-avx512.md) - coordinate AVX-512 AES-GCM assembly and proof boundaries
