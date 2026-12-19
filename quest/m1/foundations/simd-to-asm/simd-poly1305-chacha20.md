# [L] Replace x86_64 and aarch64 Rust SIMD Poly1305 and ChaCha20 intrinsics with assembly

## Goal

`rind/src/low/{x86_64,aarch64}/{poly1305,chacha20}.rs` use no `core::arch` SIMD intrinsics: 4-lane SIMD Poly1305 (`Unbounded` for `aead::Sealer`) and standalone ChaCha20 on both architectures run assembly checked by `admin/prove bytes` and `admin/apple-bytes` with Lean functional and constant-time leakage proofs, and `proofs/Rind/Poly1305Drivers.lean` and `proofs/Rind/Aarch64/ChaCha20NeonModel.lean` are deleted from `admin/lean_foundations.py` within `AGENTS.md`'s 3% speed budget.

## Plan

Decided 2026-12-18 (maintainer, `/quest-plan`): ✅ prefer audited upstream assembly (`aws-lc`, `s2n-bignum`, or existing in-tree VG routines) within the 3% speed budget, write minimal new `global_asm!` routines only for gaps, and land in parallel with `x86-kraken-isa-refinement` and `armpilot-discharge-vg` (rejected: keeping Rust intrinsics with SymCrypt axioms; Lean-generator-only emission; gating on ISA grounding first).

- **x86_64 Poly1305 (`low/x86_64/poly1305.rs`):** evaluate replacing the Rust AVX2 4-way 26-bit `Unbounded` kernel with the existing in-tree `vg_poly1305_blocks_{avx2,ifma}` assembly (with cached key powers and MCDT guards preserved) or a minimal `global_asm!` 4-way AVX2 block kernel; keep the Lean-proven `low::generic::poly1305::Poly1305` scalar fallback for short calls (`< 1024 B`) and no-AVX2 CPUs.
- **aarch64 Poly1305 (`low/aarch64/poly1305.rs`):** replace the Rust NEON 4-way 26-bit `Unbounded` kernel with a `global_asm!` NEON 4-way block kernel (or VG/aws-lc assembly if within 3% on Apple silicon and Neoverse) proven against `Rind.Spec.poly1305` on the AArch64 Lean ISA layer.
- **x86_64 and aarch64 standalone ChaCha20 (`low/{x86_64,aarch64}/chacha20.rs`):** replace the AVX2/SSSE3/NEON (`core_x4`) Rust intrinsic loops (used by `cipher::CHACHA20`, QUIC header protection, and `aead::Sealer` keystream generation) with `aws-lc` ChaCha20 assembly (already used on armv7) or minimal `global_asm!` kernels proven against RFC 8439, retiring the `ROTATE_LEFT_8` / `xor` transmutes in `Aarch64/ChaCha20NeonModel.lean`.
- Prove functional correctness and constant-time leakage for every assembly kernel in Lean, check emitted bytes (`admin/prove bytes`, `admin/apple-bytes`), run `admin/ctgrind`, `admin/ct-sde`, `admin/ct-qemu`, and `admin/ct-vartime`, and confirm no >3% regression on paired `swole` benchmarks (`chacha20`, `chacha20-poly1305`, `sealer`).
- Delete `proofs/Rind/Poly1305Drivers.lean` and `proofs/Rind/Aarch64/ChaCha20NeonModel.lean` from `proofs/`, `admin/lean_foundations.py`, `admin/prove`, and `proofs/README.md`.

## Closes

- [#2140](https://github.com/kixel-ai/rind/issues/2140)

## Related

- [Ground Lean's x86_64 ISA semantics against AeneasVerif/kraken](/quest/m1/foundations/x86-kraken-isa-refinement.md) - grounds x86_64 Lean ISA semantics for `✓`
- [Discharge VG's AArch64 ISA out of the TCB via ArmPilot Sail refinement](/quest/m1/foundations/armpilot-discharge-vg.md) - grounds AArch64 Lean ISA semantics for `✓`

## Waiting

- Maintainer: the x86_64 ChaCha20 intrinsic removal reaches an existing proof boundary. The Rust dispatch can route every AVX2 request from 256 bytes to the already-proven VG assembly and the focused Rust tests pass, but `Rind.X86_64.ChaCha20Cipher` also proves the counter-update wrapper and currently depends on the removed `cipher_avx2`/`core_6x` symbols. Should the proof migration land as this quest's first slice, or should a separate proof-bridge quest land first? (Recommended) Land the proof bridge first, then remove the intrinsic kernels in this quest so every commit stays green.
