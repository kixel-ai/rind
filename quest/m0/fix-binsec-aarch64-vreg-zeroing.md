# [S] Patch unisim_archisec AArch64 vregsinks to zero upper bits on scalar and 64-bit vector writes

## Goal

Patch `unisim_archisec`'s AArch64 `Processor::vregsinks()` (`decoder.cc:520-548`) in `flake.nix` (following the BINSEC packaging convention settled by [PR #3284](https://github.com/kixel-ai/rind/pull/3284)) so every AArch64 scalar (`B`/`H`/`S`/`D`) and 64-bit vector (`.8b`/`.4h`/`.2s`) SIMD&FP register write emits DBA zero-writes for upper bits `[8*vector_size .. 127]`, matching the ARMv8 architecture, backed by a pinned CPU-verified regression corpus (including upper-half-preserving checks for `ins`, `xtn2`, `shrn2`, and 128-bit forms), a negative check proving unpatched `unisim_archisec` fails, and an `UPSTREAM.md` entry linking [binsec/binsec#76](https://github.com/binsec/binsec/issues/76).

Non-goals: stubbing every 64-bit/scalar AArch64 mnemonic in `admin/ct-binsec` `STUBS`, disabling `binsec (aarch64)` until upstream releases, filing a duplicate upstream BINSEC issue (already filed at [binsec/binsec#76](https://github.com/binsec/binsec/issues/76)), or implementing continuous binary-wide CI lift-vs-CPU cosimulation (sequenced in [ci-binsec-lift-vs-cpu](/quest/m2/tcb/ci-binsec-lift-vs-cpu.md)).

## Plan

Decided 2026-12-31 (Orchestrator, `/quest-import` `#3297`): ✅ split [kixel-ai/rind#3297](https://github.com/kixel-ai/rind/issues/3297) into this `[S]` soundness fix patching `unisim_archisec`'s `vregsinks()` in `flake.nix` (sequenced behind [fix-false-green-zeroing-panic-and-ct-gates](/quest/m0/fix-false-green-zeroing-panic-and-ct-gates.md) / [PR #3284](https://github.com/kixel-ai/rind/pull/3284) to adopt its settled BINSEC patch packaging convention and `admin/ct-binsec`/`UPSTREAM.md` edits cleanly) plus [ci-binsec-lift-vs-cpu](/quest/m2/tcb/ci-binsec-lift-vs-cpu.md) for continuous CI cosimulation (rejected: stubbing each mnemonic in `admin/ct-binsec` `STUBS`; disabling `binsec (aarch64)`; combining the surgical `vregsinks` fix with full binary-wide CI cosimulation in one PR; folding into `fix-false-green-zeroing-panic-and-ct-gates.md` or `m1/upstream-updates.md`).

Verified root cause in pinned `unisim_archisec 0.0.14` (`flake.nix:282-288`, built into `binsec 0.11.3` at `flake.nix:270-318` for `devShells.binsec` at `flake.nix:1143`):
- Scalar writes `SetVU8/16/32/64`, `SetVS*`, and `SetVF*` (`cpu.hh:166-182`) shrink `vector_views[reg].size` to `1`, `2`, `4`, or `8`, and 64-bit vector forms call `ClearHighV(reg, 8)` → `Truncate(8)` (`cpu.hh:184-188`).
- Lane-preserving / upper-half-preserving instructions (`ins`, `xtn2`, `shrn2`, and 128-bit `.16b`/`.8h`/`.4s`/`.2d` forms) use the 2-argument `vector_write(reg, sub, value)` (`cpu.hh:147-151`), keeping `vector_views[reg].size == 16`.
- In `Processor::vregsinks()` (`decoder.cc:520-548`), the sink loop only iterates over `beg < vector_size` (and returns early when `vector_size == 0`), never emitting DBA zero-writes for bytes `[vector_size .. VUConfig::BYTECOUNT)`. Consequently, `binsec -isa aarch64 -disasm-decode 0008200e` (`rev64 v0.8b, v0.8b`) writes only bits `0..63` of `q0` and leaves bits `64..127` stale.

Trust-boundary note: patching `unisim_archisec` inside `flake.nix`'s `binsec` derivation modifies the constant-time verifier, which crosses a trust boundary (`AGENTS.md`, matching [PR #3284](https://github.com/kixel-ai/rind/pull/3284)'s `flake.nix` review gate). The implementation PR will require a maintainer pick before landing.

Implementation steps:

1. **Patch `Processor::vregsinks()` in `unisim_archisec` (`flake.nix`):**
   - Inspect the packaging convention settled when [PR #3284](https://github.com/kixel-ai/rind/pull/3284) lands (`admin/*.patch` applied in `flake.nix` alongside the `valgrind` precedent at `flake.nix:171-193`, or a `kixel-ai` fork repo pinned by hash per `CONTRIBUTING.md:400`) and apply the `vregsinks()` fix using that exact convention.
   - In `decoder.cc:520-548` (`Processor::vregsinks()`), whenever `vector_size < VUConfig::BYTECOUNT` (including `vector_size == 0` if reachable), emit DBA zero-writes covering `[vector_size .. VUConfig::BYTECOUNT)` while leaving `vector_size == VUConfig::BYTECOUNT` (e.g., `ins`, `xtn2`, `shrn2`, and 128-bit vector forms) untouched so upper lanes remain preserved.
   - Check interaction with [PR #3284](https://github.com/kixel-ai/rind/pull/3284)'s AArch64 `ext` stub in `admin/ct-binsec`: keep the stub for the separate 16-byte `dst == right` aliasing bug unless that bug is also patched in `unisim_archisec`.
2. **Add a pinned CPU-verified regression corpus and negative test:**
   - Add an automated test (wired into `admin/ct-binsec --check` or an `admin/ct-binsec` self-test runnable in `devShells.binsec` on `aarch64` Linux) that checks exact 128-bit post-states of `binsec` lifts against real AArch64 hardware across:
     - Scalar writes: `addv`, `uaddlv`, `ldr b/h/s/d`, `ldp d`, `fmov s/d`.
     - 64-bit vector permutes, narrowing, and arithmetic: `dup`, `ext`, `movi`, `rev32`, `rev64`, `shrn`, `trn1`/`trn2`, `uzp1`/`uzp2`, `xtn`, `zip1`/`zip2`, `add`, `eor`, `ushr`, `mov`.
     - Upper-half-preserving instructions (must NOT zero upper bits): `ins`, `xtn2`, `shrn2`, and 128-bit `.16b`/`.8h`/`.4s`/`.2d` forms.
   - Include a negative check proving unpatched `unisim_archisec` (`rev64 v0.8b, v0.8b` leaving `q0{127..64}` stale) fails the regression check (`AGENTS.md`).
3. **Document in `UPSTREAM.md` without filing a duplicate upstream issue:**
   - Upstream report already exists at [binsec/binsec#76](https://github.com/binsec/binsec/issues/76) ("AArch64: a write to a scalar or 64-bit SIMD&FP register keeps the register's upper bits", opened 2026-12-21); do not file a duplicate upstream issue.
   - Add an entry under `## Constant-time analysis` (`UPSTREAM.md:64-229`) describing the bug, reproduction (`binsec -isa aarch64 -disasm-decode 0008200e`), `flake.nix` patch workaround, link to [binsec/binsec#76](https://github.com/binsec/binsec/issues/76), and removal condition, and cite that entry in `flake.nix` (`CONTRIBUTING.md:402-404`).
4. **Verify end-to-end on `aarch64` Linux:**
   - Run the new regression corpus and negative test inside `nix develop .#binsec`.
   - Re-run all AArch64 `admin/ct-binsec` regions (`nix develop .#binsec --command admin/ct-binsec --timeout 480`) on `aarch64` Linux (`azure-arm`) to confirm every region passes cleanly with accurate upper-half zeroing (if accurate zeroing exposes any real constant-time leak in `rind`, stop and follow `SECURITY.md`).
   - Run `admin/ct-binsec --check`, `sh/dispatch.sh task nix`, and `just ci`.

## Hosts

- linux - builds and runs `nix develop .#binsec` and `admin/ct-binsec`
- aarch64 - runs native AArch64 CPU verification and all AArch64 `admin/ct-binsec` regions

## Required

- [Close false-green holes in zeroing tests, panic-lints, and constant-time gates](/quest/m0/fix-false-green-zeroing-panic-and-ct-gates.md) - settles the `flake.nix` BINSEC patch packaging convention and `admin/ct-binsec`/`UPSTREAM.md` changes in [PR #3284](https://github.com/kixel-ai/rind/pull/3284)

## Closes

- [#3297](https://github.com/kixel-ai/rind/issues/3297)

## Related

- [Cosimulate BINSEC lifts and stubs against real CPU execution in CI](/quest/m2/tcb/ci-binsec-lift-vs-cpu.md) - follow-up continuous CI cosimulation catching future `unisim_archisec`/BINSEC mislifts
