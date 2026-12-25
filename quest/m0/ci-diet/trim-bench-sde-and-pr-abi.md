# [S] Trim bench.yml legacy tiers, x86-cpu SDE overhead, and PR abi-check scope

## Goal

Save ~700 scheduled job-min/mo and speed up PR merge-queue builds touching `rind/src/low/` by dropping 4 pre-AVX2 legacy rows from weekly `bench.yml` (kept on `workflow_dispatch`), removing the duplicate SDE model and adapter-crate test overhead in `x86-cpu.yml`, and scoping PR merge-queue `[tests.abi-check]` to `rind --lib` (dropping `rind-tests` from the PR rerun while keeping full-suite `abi-check` nightly).

Non-goals: dropping any distinct x86_64 CPU dispatch path (including runtime `MCDT_NO` CPUID selection) from SDE verification; skipping ABI clobber checks on any hand-wrapped `asm_call!` routine or `abi_inventory`.

## Plan

Decided 2026-12-24 (maintainer, `/quest-plan` test/CI audit, refined in review to preserve every distinct SDE dispatch path and every `asm_call!` trampoline): ✅ drop 4 pre-AVX2 weekly `bench.yml` rows, deduplicate identical SDE path sets and scope `x86-cpu.yml` to `-p rind -p rind-tests`, and narrow PR `abi-check` to `rind --lib` (rejected: keeping PR `abi-check` full-suite; keeping all three as-is).

Implementation scope:

1. **`bench.yml` (~-520 min/mo)**:
   - Exclude the 4 legacy pre-AVX2 x86_64 rows (`no-avx`, `no-aes`, `no-ssse3`, `generic`) from scheduled weekly runs while keeping `native`, `no-ifma`, `no-avx512`, `no-adx`, `portable`, plus the `aarch64` and `armv7` rows; keep all rows selectable via `workflow_dispatch`.
2. **`x86-cpu.yml` & `admin/x86-cpu` (~-180 min/mo)**:
   - Remove only genuinely identical dispatch-path duplicates from `admin/x86-cpu`'s `MODELS` (specifically `Diamond Rapids`, whose `PATHS` are identical to `Granite Rapids`, reducing 16 → 15 models while retaining all 15 distinct dispatch-path sets including `Arrow Lake`, `Sierra Forest`, and `Nova Lake` so runtime `MCDT_NO` and AVX-512/FP16/AVX-IFMA CPUID selection stays verified).
   - Scope `x86-cpu.yml`'s SDE test runs to `-p rind -p rind-tests` (skipping the 8 adapter crates, which carry no CPU-feature dispatch). Drop the 6 separate SLH-DSA SHAKE jobs if not already removed by [kixel-ai/rind#2739](https://github.com/kixel-ai/rind/pull/2739).
3. **PR merge-queue `abi-check`**:
   - In `sh/abi-check.sh`, add a `--lib` (or `CHECK_QUEUE=1`) mode running `cargo nextest run -p rind --lib --target "$target" --locked --cargo-profile test-fast` under `--cfg rind_abi_check`, used by `queue-build.yml` (`CHECK_MODULES: rs abi-check`) and local `just ci`; keep the full `-p rind -p rind-tests` sweep in nightly `check.yml`.
   - Unlike filtering to `test(/::abi$/)`, running all of `rind --lib` keeps `abi_inventory` AND exercises every production `asm_call!` wrapper (VG ChaCha20, ChaCha20-Poly1305, X25519, RSA, aws-lc SHA/Montgomery, ARM `vpaes_armv7`, etc.) while dropping the slower `rind-tests` integration binaries from the PR rerun. Verify before landing that no `asm_call!` site in `rind/src/low/` is only reached via `rind-tests` (adding a minimal `rind --lib` unit test if any is found).
4. Verify with `just ci` and local `sh/abi-check.sh` / `admin/x86-cpu` self-checks.

## Related

- [Run bench.yml on Azure self-hosted runners](/quest/m5/bench/azure-bench-workflow.md) - touches `bench.yml` matrix
- [kixel-ai/rind#2764](https://github.com/kixel-ai/rind/pull/2764) - removes Quest bisect input from `bench.yml`
- [kixel-ai/rind#2739](https://github.com/kixel-ai/rind/pull/2739) - removes SLH-DSA (and its 6 `x86-cpu.yml` SHAKE jobs)
