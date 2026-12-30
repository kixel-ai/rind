# [M] Single-boundary MCDT for vendored VG Poly1305 and ChaCha20-Poly1305

## Goal

Eliminate the ~75.8 ns/call redundant `stmxcsr`/`ldmxcsr`/`lfence` round-trip paid on `MCDT_NO` CPUs (Intel Granite Rapids, AMD Zen 4/5) by vendored VG Poly1305 and ChaCha20-Poly1305 routines:

- Strip `call {vg_mcdt_enter}` (and its test/branch) from the only two vendored VG files in `rind` that emit it (`rind/src/low/x86_64/vg/vg_poly1305_blocks_ifma.rs` and `vg_poly1305_blocks_avx2.rs`), maintained cleanly in `admin/import-vg`, and prove both over VG's existing unguarded `inner` proofs.
- Switch the four Rust wrappers (`rind/src/low/x86_64/poly1305.rs` `update_ifma`/`update_avx2` and `chacha20poly1305.rs` `seal_ifma`/`open_ifma`) from `Mcdt::enter_restoring()` to `Mcdt::enter()` (matching every other x86_64 VG routine in `rind`, where `Mcdt::enter()` is 0 ns on `MCDT_NO` CPUs and sets/restores MXCSR once on vulnerable Intel CPUs).
- Delete `rind/src/low/x86_64/vg/vg_mcdt_enter.rs` and `Mcdt::enter_restoring()` (`rind/src/low/mcdt.rs`, `mcdt_none.rs`, `admin/vg-bridges`).
- Re-measure and retune `HaveIfmaForVgChaCha20Poly1305` and `VG_FROM` cutoffs on `MCDT_NO` CPUs (Granite Rapids, Zen 4/5) and MCDT-affected Intel CPUs so IFMA activates at shorter lengths where it now wins.

Non-goals: weakening MCDT mitigation on Intel CPUs without `MCDT_NO` (`admin/ct-vartime` continues to enforce `Mcdt::enter()` coverage over every MCDT instruction), or writing a new 4-way AVX2 stitched ChaCha20-Poly1305 assembly kernel for Zen 3/Arrow Lake.

## Plan

Decided 2026-12-24 (maintainer, `/quest-plan`): ✅ re-measure and retune on Granite Rapids, Zen 4 and Zen 5, and on an Intel CPU that needs the mitigation where one is available.

[PR #2837](https://github.com/kixel-ai/rind/pull/2837) implements the single boundary. `rind/src/low/x86_64/{poly1305,chacha20poly1305}.rs` enter the mitigation once, with `Mcdt::enter()`, and VG's two vector Poly1305 routines no longer enter it themselves. Zen 5 was measured again with it, and its cutoffs (321 B for both) and `VG_FROM` (512 B) stay. Still set from before it, when each IFMA call also paid to restore MXCSR, are `runs_vg`'s Intel (705 B seal, 449 B open) and Zen 4 (865 B, 577 B) cutoffs in `rind/src/low/x86_64/cpu.rs`.

1. Run paired sweeps of `chacha20_poly1305`'s seal and open, with 13 bytes of AAD, from 64 B to 16 KiB, using 16-byte steps through 1 KiB, forcing each one-pass routine in turn, on Granite Rapids (`azure-x64`) and Zen 4. Add an Intel CPU that needs the mitigation if one is available: it still pays the entry, so its crossover may differ from Granite Rapids'.
2. Check the streaming cutoff with paired `aead_sealer` sweeps. Set each family's cutoffs to the first length from which IFMA stays ahead, or confirm the ones there. Split Intel's if the two kinds need different ones.
3. Update ALGORITHMS.md's table and the paragraph below it.
4. Run `admin/prove lean --changed`, since the proofs read `runs_vg`, and `just ci`. A changed `HUMAN_REVIEWED_FOUNDATIONS` or `ENVIRONMENT` hash is the maintainer's to review.

## Hosts

- linux - Lean proof checking, `admin/ct-vartime`, and `admin/ct-sde` run on Linux
- x86_64 - x86_64 AVX-512 IFMA benchmarking (`azure-x64`) and SDE checks require x86_64

## Related

- [Prune vendored VG proofs to owned high-win routines](/quest/m0/proof-speed/prune-vg-proofs/README.md) - removing `vg_mcdt_enter` lets VG pruning sever the unused `Mcdt` proof module too
