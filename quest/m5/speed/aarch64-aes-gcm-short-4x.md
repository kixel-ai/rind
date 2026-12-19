# [M] Unroll aarch64 AES-GCM short() four blocks at a time

## Goal

Unroll aarch64's one-pass AES-GCM `short()` path four blocks at a time (interleaving AES rounds and 4-way PMULL without per-block reduction branching) to speed up 64 B-240 B seals and 64 B-496 B opens on Apple silicon and Neoverse while preserving the Lean proof of `short()`.

Non-goals: modifying the stitched s2n-bignum bulk kernels or regressing the <= 32 B fast path.

## Plan

Decided 2026-12-09 (maintainer, `/quest-plan`):
- ✅ Unroll aarch64 `short()` four blocks at a time for 64 B-240 B seals and 64 B-496 B opens (rejected: Drop).
- ✅ Keep Lean proofs green in the same PR so `aes{128,256}-gcm/*` never loses its `✓` in `docs/benchmarks.md` (rejected: land speed first and defer Lean proofs to m4). Amended 2026-12-16 (maintainer, `/quest-plan`): ✅ allow shipping the 4x unroll behind `#[cfg(not(feature = "proof"))]` first in [fast-unproven-splits](/quest/m1/proof-feature/fast-unproven-splits.md) (updating `benchmarks/verified.toml` for the `!proof` series so unproven timings carry no proven mark); this quest remains open to prove the 4x unroll on foundations and remove the split.

Why:
- `short()` in `rind/src/low/aarch64/aes_gcm.rs` (migrated from Rust intrinsics to `global_asm!` in [simd-to-asm/aarch64-aes-gcm](/quest/m1/foundations/simd-to-asm/aarch64-aes-gcm.md), maintainer 2026-12-18) handles up to 15 blocks (240 B) sealed and 31 blocks (496 B) opened, but its per-block loop encrypts one counter block per iteration and reduces GHASH one block at a time with a runtime `power == 0` branch and table lookup.
- Apple M4/M5 and Neoverse N2/V2 have 2-4 AES/PMULL execution pipes that a 4-block interleaved loop can saturate without waiting on the out-of-order window across unknown-length loop iterations.

Implementation:
- The Apple silicon baseline is clean: [kixel-ai/rind#1913](https://github.com/kixel-ai/rind/pull/1913) pinned the inlining of `seal`/`open` and the DIT entry, which unrelated edits had moved. Check `AesGcm::seal`'s disassembly still holds one frame around `short()` after the change.
- Implement the 4-block interleaved `short()` path in AArch64 `global_asm!` (no `core::arch` SIMD intrinsics, coordinating with [simd-to-asm/aarch64-aes-gcm](/quest/m1/foundations/simd-to-asm/aarch64-aes-gcm.md)) so each 4-block step interleaves AES rounds (`aese`/`aesmc`) and four PMULL Karatsuba products without per-block `power == 0` reduction branching across AAD, message, and length blocks, falling into the per-block tail for the remaining 0-3 blocks and preserving the <= 32 B fast path untouched if 4-way setup adds overhead there.
- Re-check `SHORT_SEAL_BLOCKS` (currently 15) and `SHORT_OPEN_BLOCKS` (currently 31) crossovers against s2n-bignum's 8-way and 4-way stitched kernels on Apple silicon (`kixtop`/`mini`) and Neoverse N2.
- Prove the 4-way assembly routine in Lean on the `ArmPilot`/Sail-grounded AArch64 ISA layer (`proofs/Rind/Aarch64/AesGcmShort.lean` and `proofs/Rind/Aarch64/AesGcmAead.lean`, removing any `#[cfg(not(feature = "proof"))]` split added by [fast-unproven-splits](/quest/m1/proof-feature/fast-unproven-splits.md) once proven on foundations), and verify with `admin/prove bytes`, `admin/apple-bytes`, `admin/prove lean`, `admin/ct-qemu`, `kernels_match_composed`, `counter_wraps`, and paired `swole bench` runs across `32B`, `quic-32B`, `quic-64B`, `quic-128B`, `quic-256B`, `quic-512B`, and `1350B`.

## Related

- [Replace aarch64 Rust AES, CBC, CTR, AES-GCM, and GHASH intrinsics with assembly](/quest/m1/foundations/simd-to-asm/aarch64-aes-gcm.md) - moves `short()` to assembly so this 4x unroll is written and proven in assembly rather than Rust intrinsics
