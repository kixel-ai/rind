# [S] Reduce P-521 differential and vector test cost under emulation and ctgrind

## Goal

Profile `p521::ec_oracle` and `mid::p521::test::multiplications_match_double_and_add` under ARMv7 QEMU, and `high::agreement::tests::wycheproof_p521` (plus any participating `--lib` P-521 tests) under `admin/ctgrind` after [extract-rind-tests-and-oracles](/quest/m0/dev-speed/extract-rind-tests-and-oracles.md), then split single-threaded test corpora and remove redundant setup so wall time and slowest-shard duration drop materially without reducing inputs, oracle independence, or `.config/nextest.toml` hang bounds.

Non-goals: dropping test vectors, relaxing hang bounds, weakening oracle independence, or skipping ARMv7 tiers.

## Plan

- Reproduce baselines on the moved test layout after [kixel-ai/rind#2045](https://github.com/kixel-ai/rind/pull/2045): run the underlying ARMv7 `cargo nextest run` commands from `sh/armv7.sh` directly with `-E 'test(p521)'` (since `sh/armv7.sh:38-40` does not forward arguments, measuring QEMU Cortex-A15 and NEON-masked separately), and measure `admin/ctgrind` only on tests that `admin/ctgrind` executes (`high::agreement::tests::wycheproof_p521` and participating `--lib` tests; `p521::ec_oracle` stays in `crosschecks_curves` outside `admin/ctgrind`).
- Profile oracle setup, scalar arithmetic, and vector parsing separately under each profile. Share immutable setup or vector parsing only where `rind` and the independent oracle still evaluate every input independently.
- Split single-threaded corpora (`high::agreement::tests::wycheproof_p521`, `mid::p521::test::multiplications_match_double_and_add`, and `p521::ec_oracle`) into parallel nextest cases using deterministic exhaustive partitions with an asserted expected case count and a negative missing-shard check so no case is silently omitted.
- Compare before and after total suite wall time and slowest-shard duration under QEMU Cortex-A15, NEON-masked QEMU, and `admin/ctgrind`, retaining every rejection case, architecture check, and hang bound.

## Required

- [Extract integration tests and differential oracles into rind-tests](/quest/m0/dev-speed/extract-rind-tests-and-oracles.md) - moves `rind/tests/crosschecks_curves.rs` into `rind-tests`

## Closes

- [#2060](https://github.com/kixel-ai/rind/issues/2060)
