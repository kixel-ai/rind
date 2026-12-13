# [S] Bump swole past SwoleSim cutover and drop bench Valgrind ADX workarounds

## Goal

Update rind's pinned `swole` flake input and `rind-bench` harness revision past `kixel-ai/swole#343` (SwoleSim cutover), drop the Valgrind ADX workarounds from `flake.nix`'s `devShells.bench`, count Graviola's non-threaded `rustls` rows in `.github/workflows/bench.yml` once verified under SwoleSim, and update benchmark documentation and comments to describe SwoleSim instead of Valgrind.

Non-goals: removing `VALGRIND_BUG_494162` from `admin/ctgrind` or `rind/src/low/x86_64/cpu.rs` (`ctgrind` still runs under Valgrind); counting `rustls_(full|resumed)_handshake_threads[` (threaded handshake instruction counts remain scheduler-dependent); changing benchmark hosts or splicing pre-SwoleSim and SwoleSim instruction-count series.

## Plan

Upstream [kixel-ai/swole#343](https://github.com/kixel-ai/swole/pull/343) merged on 2026-12-13, making SwoleSim the only `sim` backend and deleting swole's Valgrind pin (with maintainer approval there to accept SwoleSim's hardware-dispatched `Ir` as the new baseline series).

- **Pin bump (move together):** bump `inputs.swole.url` in `flake.nix` (`flake.lock`) and the `swole` dev-dependency rev in `rind-bench/Cargo.toml` (`Cargo.lock`) to the same `kixel-ai/swole` `main` commit past `#343` (at least `efa189299e`, which also carries SwoleSim's kernel-file and descriptor fixes). Refresh `docs/benchmarks.md`'s pinned `swole` rev via `admin/bench-report` so `[tests.bench]` stays green, and confirm `cargo vet --locked` passes (`supply-chain/config.toml` already sets `audit-as-crates-io = false` for `swole` and `swole-macros`).
- **Drop Valgrind ADX workarounds in `devShells.bench` (`flake.nix`):** remove `env.VALGRIND_BUG_494162 = "1"` and the `grep -qw adx /proc/cpuinfo` `shellHook` from `devShells.bench`. Leave `VALGRIND_BUG_494162` intact in `admin/ctgrind`, `rind/src/low/x86_64/cpu.rs`, and `UPSTREAM.md` ("Valgrind hides ADX from `cpuid`"), where Valgrind is still used for constant-time testing.
- **Workflow & `UNCOUNTED` (`.github/workflows/bench.yml`):**
  - Update the `instructions` job comments from Valgrind to SwoleSim.
  - Run `sh/subshell.sh bench -- swole sim` locally across `rind-bench`'s non-threaded selection to verify every target builds and counts cleanly under SwoleSim without loud failures in setup or baselines.
  - Once Graviola's non-threaded `rustls` rows are verified to emit and count cleanly under SwoleSim, narrow `UNCOUNTED` in `.github/workflows/bench.yml` to exclude only `rustls_(full|resumed)_handshake_threads[` and update the comments there and in `rind-bench/benches/rustls.rs`. Keep threaded handshake rows excluded because scheduler interleaving makes their counts non-deterministic.
  - Schema check: `sim --report` v3 (`skipped_by_valgrind` -> `skipped_by_sim`) and `swole doctor --json` v2 (`valgrind_cpu_features` -> `sim_cpu_features`) have no callers in `rind` today; verify `admin/bench-report` and `sh/bench-select.sh` still work cleanly.
- **Docs & comments:** update `flake.nix`'s `inputs.swole` comment, `CONTRIBUTING.md`'s `swole sim` section, and `TESTING.md`'s scheduled-workflows description of `bench`'s `instructions` job (SwoleSim instead of Valgrind, hardware CPUID paths such as SHA-NI/AVX-512, and updated Graviola/threaded exclusion notes).
- **Verification:**
  - Run `sh/subshell.sh bench -- swole sim` locally on x86_64 Linux over `rustls` (confirming Graviola non-threaded rows count), `sha2` (confirming expected SHA-NI hardware dispatch), and the full non-threaded `instructions` selection.
  - Dispatch `.github/workflows/bench.yml` on the PR branch (narrowed with `-f benches='rustls sha2'` or `-f benchmarks=...`) to verify the `instructions` job in CI.
  - Run `just ci` locally.

## Closes

- [#1876](https://github.com/kixel-ai/rind/issues/1876)

## Related

- [Speed regressions fail the weekly bench by its second run after they land](/quest/m5/bench/README.md) - weekly bench workflow and gating
