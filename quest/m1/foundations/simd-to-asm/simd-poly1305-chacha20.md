# [L] Replace x86_64 and aarch64 Rust SIMD Poly1305 and ChaCha20 intrinsics with assembly

## Goal

`rind/src/low/{x86_64,aarch64}/{poly1305,chacha20}.rs` use no `core::arch` SIMD intrinsics: 4-lane SIMD Poly1305 (`Unbounded` for `aead::Sealer`) and standalone ChaCha20 on both architectures run assembly checked by `admin/prove bytes` and `admin/apple-bytes` with Lean functional and constant-time leakage proofs, and `proofs/Rind/Poly1305Drivers.lean` and `proofs/Rind/Aarch64/ChaCha20NeonModel.lean` are deleted from `admin/lean_foundations.py` within `AGENTS.md`'s 3% speed budget.

## Plan

Decided 2026-12-18 (maintainer, `/quest-plan`): ✅ prefer audited upstream assembly (`aws-lc`, `s2n-bignum`, or existing in-tree VG routines) within the 3% speed budget, write minimal new `global_asm!` routines only for gaps, and land in parallel with `x86-kraken-isa-refinement` and `armpilot-discharge-vg` (rejected: keeping Rust intrinsics with SymCrypt axioms; Lean-generator-only emission; gating on ISA grounding first).

- **x86_64 Poly1305 (`low/x86_64/poly1305.rs`):** evaluate replacing the Rust AVX2 4-way 26-bit `Unbounded` kernel with the existing in-tree `vg_poly1305_blocks_{avx2,ifma}` assembly (with cached key powers and MCDT guards preserved) or a minimal `global_asm!` 4-way AVX2 block kernel; keep the Lean-proven `low::generic::poly1305::Poly1305` scalar fallback for short calls (`< 1024 B`) and no-AVX2 CPUs.
- **AArch64 Poly1305** — Decided 2026-12-20 (maintainer, `/quest-run`): ✅ accept the Aeneas-proven generic 64-bit Rust implementation despite the unpublished streaming `aead_sealer` regressions. Reject keeping NEON and a length-dispatched hybrid, narrowing the remaining scope to x86_64 Poly1305.
- Prove functional correctness and constant-time leakage for every assembly kernel in Lean, check emitted bytes (`admin/prove bytes`, `admin/apple-bytes`), run `admin/ctgrind`, `admin/ct-sde`, `admin/ct-qemu`, and `admin/ct-vartime`, and confirm no >3% regression on paired `swole` benchmarks (`chacha20`, `chacha20-poly1305`, `sealer`).
- Remove the obsolete AArch64 section from `Poly1305Drivers.lean`; the remaining x86_64 driver model is retired with the x86_64 Poly1305 implementation.

### Progress

- Both standalone ChaCha20 implementations now use existing assembly for long requests. [The x86_64 slice](https://github.com/kixel-ai/rind/pull/2242) retained HACL* for short inputs. AArch64 retains cifra's scalar loop below 192 bytes with SVE2 or 256 bytes with NEON alone and drops the NEON transmute model.
- [Paired sealer measurements](https://github.com/kixel-ai/rind/pull/2320) ruled out generic Rust at 16 KiB on Neoverse V3 (+5.53%) and Apple M5 Pro (+16.56%). Radix64 also missed the budget on Apple (+18.06%). The registered NEON update there meets both large rows but regresses 16 B by 6.93%.

### Remains

Decided 2026-12-20 (afk, `/quest-afk`): [as advised for the x86_64 slice](https://github.com/kixel-ai/rind/pull/2242), dispatch per call over the existing scalar state. Do not latch the backend on the first large call.

Decided 2026-12-21 (maintainer, /quest-yolo): ✅ approve +4.73% AVX2-only Intel 1350 B waiver on the unpublished streaming-sealer row and land the VG AVX2/IFMA Poly1305 streaming path, retiring Poly1305Drivers.lean and 8 proof modules.

## Closes

- [#2140](https://github.com/kixel-ai/rind/issues/2140)

## Related

- [Ground Lean's x86_64 ISA semantics against AeneasVerif/kraken](/quest/m1/foundations/x86-kraken-isa-refinement.md) - grounds x86_64 Lean ISA semantics for `✓`
- [Discharge VG's AArch64 ISA out of the TCB via ArmPilot Sail refinement](/quest/m1/foundations/armpilot-discharge-vg.md) - grounds AArch64 Lean ISA semantics for `✓`
