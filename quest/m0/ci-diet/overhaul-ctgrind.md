# [M] Overhaul ctgrind.yml to cut ~60% runtime and eliminate flakes

## Goal

Beyond [kixel-ai/rind#2763](https://github.com/kixel-ai/rind/issues/2763)'s `build` debug cut, bring `.github/workflows/ctgrind.yml` from ~1,232 min/wk down to ~480 min/wk (~-3,260 job-min/mo) and eliminate its timeout/runner-flake rate while keeping full release constant-time checks across every shipping x86_64/ARMv7/ARMv6 tier, LTO/`opt-z` profiles, and portable cross targets.

Non-goals: dropping any distinct x86_64 release tier (`no-adx`, `no-avx2`, `no-avx`, `no-aes`, `no-ssse3`), `armv6` portable Valgrind, or `profile (opt-z)` (whose current failure must be investigated/fixed separately, not masked); duplicating [kixel-ai/rind#2763](https://github.com/kixel-ai/rind/issues/2763)'s removal of `debug` from the `build` matrix.

## Plan

Decided 2026-12-24 (maintainer, `/quest-plan` test/CI audit, refined in review to preserve every distinct shipping-tier CT path): ✅ replace `portable-targets` Valgrind-in-QEMU (`riscv64`, `s390x`, `i686`) with `admin/ct-qemu` after porting markers and portable CT tests, delete remaining `debug` Valgrind rows (`portable` and `armv7`), and build once + 3-shard `x86_64-sde`; keep all 5 `x86_64-portable` release tiers, `armv6`, and `profile (opt-z)` because each exercises distinct shipping codegen or optimization paths not covered elsewhere (rejected: dropping `no-avx2`/`no-avx`/`no-aes`, `armv6`, or `profile (opt-z)`; keeping `ctgrind.yml` as-is).

Implementation scope:

1. **Port `admin/ct-qemu` to `riscv64`, `s390x`, and `i686`, then replace `portable-targets` Valgrind-in-QEMU (~509m/wk → ~9m/wk, ~-2,165 min/mo)**:
   - Implement architectural no-op trace markers and target wiring in `rind/src/low/ct_qemu.rs`, `admin/ct-qemu-plugin.c`, and `admin/ct-qemu` for `riscv64-unknown-linux-gnu`, `s390x-unknown-linux-gnu`, and `i686-unknown-linux-gnu`, including planted-leak tests (`ct_qemu_planted_*`) that must fail.
   - Audit every secret-marked portable unit path currently covered by `portable-targets` (`admin/ctgrind unit`) and ensure each primitive has a `ct_qemu_*` test using `ct_qemu::bytes`/`ct_qemu::extreme` (extending the portable `ct_qemu` suite already used by `loongarch64-qemu`).
   - Explicit coverage trade-off: `admin/ct-qemu` compares two-seed instruction/memory traces rather than Valgrind memcheck taint over the full unit suite; full Valgrind taint on the identical portable Rust source remains covered by `portable` (x86_64 64-bit & 32-bit limbs) and `aarch64-portable`, while `ct-qemu` + `admin/ct-vartime` catches target-specific LLVM lowering regressions (such as branchy selects on `riscv64`) in ~3 min per target.
   - Only after all three new `ct-qemu` jobs pass and reject their planted leaks, delete the `portable-targets` Valgrind-in-QEMU matrix and the `ctgrind-riscv64`, `ctgrind-s390x`, and `ctgrind-i686` cross-Valgrind derivations from `flake.nix` (keep `ctgrind-armv6` for the retained `armv6` job).
2. **Delete remaining `debug` Valgrind rows (~-169 min/wk = ~-732 min/mo)**:
   - Remove `debug` from `portable` (`64-bit limbs, debug` alone is 100.8m/wk) and `armv7` (3 debug rows = 68.6m/wk; also cuts exposure to hosted arm64 runners lacking AArch32). Release builds are what ship.
3. **Build once + shard `x86_64-sde` (~119m/wk → ~35m/wk, ~-364 min/mo)**:
   - Replace the 20–25 individual `x86_64-sde` jobs (each installing Nix+SDE and compiling `rind` from scratch for one 15s trace) with one build job uploading the compiled test binary artifact + 3 sharded SDE trace jobs (matching `x86-cpu.yml`'s pattern).
   - Keep `sh/select-jobs.sh` and `admin/check-vg-traces` (or `admin/testing` if landing first) aligned with the sharded SDE job so every `ct_sde_*` test stays verified.
4. **Explicitly retained**: all 5 `x86_64-portable` release tiers (`no-adx`, `no-avx2`, `no-avx`, `no-aes`, `no-ssse3`), `armv6` (portable ARMv6 Valgrind, 23m/wk, also relied on by `/quest/m4/extract-rind-low.md`), and `profile` (`lto` and `opt-z`, since fat-LTO `opt-level = "z"` cannot be checked by pre-LTO `admin/ct-vartime`).
5. Verify with a targeted `workflow_dispatch` of `ctgrind.yml` and `just ci`.

## Related

- [kixel-ai/rind#2763](https://github.com/kixel-ai/rind/issues/2763) - removes `debug` from `ctgrind.yml`'s `build` matrix (complementary)
- [Replace TESTING.md mirror and admin/testing with a focused VG trace check](/quest/m0/ci-diet/drop-testing-mirror.md) - checks `x86_64-sde` test coverage in `ctgrind.yml`
- [Extract rind/src/low into a single internal rind-low crate](/quest/m4/extract-rind-low.md) - relies on the retained `armv6` job
