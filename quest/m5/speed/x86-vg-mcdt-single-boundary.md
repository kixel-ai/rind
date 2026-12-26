# [S] Retune VG's ChaCha20-Poly1305 cutoffs on Granite Rapids and Zen 4

## Goal

The lengths from which rind seals and opens ChaCha20-Poly1305 with VG's AVX-512 IFMA routines on Intel and Zen 4 are set from measurements of the current code, so that no length runs the slower of the two one-pass routines by more than 3%.

Non-goals: weakening the MCDT mitigation on Intel CPUs without `MCDT_NO`, a shared cutoff for all families, or a new assembly kernel.

## Plan

Decided 2026-12-24 (maintainer, `/quest-plan`): ✅ re-measure and retune on Granite Rapids, Zen 4 and Zen 5, and on an Intel CPU that needs the mitigation where one is available.

The code change landed first: `rind/src/low/x86_64/{poly1305,chacha20poly1305}.rs` enter the mitigation once, with `Mcdt::enter()`, and VG's two vector Poly1305 routines no longer enter it themselves. Zen 5 was measured again with it, and its cutoffs (321 B for both) and `VG_FROM` (512 B) stay. Still set from before it, when each IFMA call also paid to restore MXCSR, are `runs_vg`'s Intel (705 B seal, 449 B open) and Zen 4 (865 B, 577 B) cutoffs in `rind/src/low/x86_64/cpu.rs`.

1. Run paired sweeps of `chacha20_poly1305`'s seal and open, with 13 bytes of AAD, from 64 B to 1 KiB in 16-byte steps, forcing each one-pass routine in turn, on Granite Rapids (`azure-x64`) and Zen 4. Add an Intel CPU that needs the mitigation if one is available: it still pays the entry, so its crossover may differ from Granite Rapids'.
2. Set each family's cutoffs to the first length from which IFMA stays ahead, or confirm the ones there. Split Intel's if the two kinds need different ones.
3. Update ALGORITHMS.md's table and the paragraph below it.
4. Run `admin/prove lean --changed`, since the proofs read `runs_vg`, and `just ci`. A changed `HUMAN_REVIEWED_FOUNDATIONS` or `ENVIRONMENT` hash is the maintainer's to review.

## Hosts

- x86_64 - the sweeps need AVX-512 IFMA: Granite Rapids (`azure-x64`) and Zen 4
