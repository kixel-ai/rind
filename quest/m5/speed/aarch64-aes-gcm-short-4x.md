# [M] Unroll aarch64 AES-GCM short() four blocks at a time

## Goal

Unroll aarch64's one-pass AES-GCM `short()` path four blocks at a time (interleaving AES rounds and 4-way PMULL without per-block reduction branching) to speed up 64 B-240 B seals and 64 B-496 B opens on Apple silicon and Neoverse while preserving the Lean proof of `short()`.

Non-goals: modifying the stitched s2n-bignum bulk kernels or regressing the <= 32 B fast path.

## Plan

Decided 2026-12-09 (maintainer, `/quest-plan`):
- ✅ Unroll aarch64 `short()` four blocks at a time for 64 B-240 B seals and 64 B-496 B opens (rejected: Drop).
- ✅ Keep Lean proofs green in the same PR so `aes{128,256}-gcm/*` never loses its `✓` in `docs/benchmarks.md` (rejected: land speed first and defer Lean proofs to m4). Amended 2026-12-16 (maintainer, `/quest-plan`): ✅ allow shipping the 4x unroll behind `#[cfg(not(feature = "proof"))]` first in [fast-unproven-splits](/quest/m1/proof-feature/fast-unproven-splits.md) (updating `benchmarks/verified.toml` for the `!proof` series so unproven timings carry no proven mark); this quest remains open to prove the 4x unroll on foundations and remove the split.

Why:
- `short()` in `rind/src/low/aarch64/aes_gcm.rs` handles up to 15 blocks (240 B) sealed and 31 blocks (496 B) opened, but its loop encrypts one counter block per iteration and calls `Aggregate::add` per block with a runtime `if self.power == 0` reduction branch and `POWERS[self.power]` table lookup.
- Apple M4/M5 and Neoverse N2/V2 have 2-4 AES/PMULL execution pipes that a 4-block interleaved loop can saturate without waiting on the out-of-order window across unknown-length loop iterations.

Implementation:
- The Apple silicon baseline is clean: [kixel-ai/rind#1913](https://github.com/kixel-ai/rind/pull/1913) pinned the inlining of `seal`/`open` and the DIT entry, which unrelated edits had moved. Check `AesGcm::seal`'s disassembly still holds one frame around `short()` after the change.
- Add a 4-block interleaved loop inside `short()` that encrypts four counter blocks round-by-round (`vaeseq_u8`/`vaesmcq_u8`) and accumulates four PMULL Karatsuba products per step, updating `Aggregate` so group alignment handles the runtime starting power `(n - 1) % 8 + 1` across AAD, message, and length blocks (for example by realigning groups so 4-block message chunks start on a fixed power or indexing consecutive 4-power slices without the per-block `power == 0` branch). Fall into the existing per-block tail for the remaining 0-3 blocks, and preserve the <= 32 B path untouched if 4-way setup adds overhead there.
- Re-check `SHORT_SEAL_BLOCKS` (currently 15) and `SHORT_OPEN_BLOCKS` (currently 31) crossovers against s2n-bignum's 8-way and 4-way stitched kernels on Apple silicon (`kixtop`/`mini`) and Neoverse N2.
- Update `proofs/Rind/Aarch64/AesGcmShort.lean` and `proofs/Rind/Aarch64/AesGcmAead.lean` in the same PR (removing any `#[cfg(not(feature = "proof"))]` split added by [fast-unproven-splits](/quest/m1/proof-feature/fast-unproven-splits.md) once the 4x path is proven on foundations), and verify with `admin/prove lean`, `admin/ct-qemu`, `kernels_match_composed`, `counter_wraps`, and paired `swole bench` runs across `32B`, `quic-32B`, `quic-64B`, `quic-128B`, `quic-256B`, `quic-512B`, and `1350B`.
