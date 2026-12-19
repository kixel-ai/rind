# [S] Bump swole past SwoleSim cutover and drop bench Valgrind ADX workarounds

## Goal

Update rind's pinned `swole` flake input and `rind-bench` harness revision past `kixel-ai/swole#343` (SwoleSim cutover), drop the Valgrind ADX workarounds from `flake.nix`'s `devShells.bench`, count Graviola's non-threaded `rustls` rows in `.github/workflows/bench.yml` once verified under SwoleSim, and update benchmark documentation and comments to describe SwoleSim instead of Valgrind.

Non-goals: removing `VALGRIND_BUG_494162` from `admin/ctgrind` or `rind/src/low/x86_64/cpu.rs` (`ctgrind` still runs under Valgrind); counting `rustls_(full|resumed)_handshake_threads[` (threaded handshake instruction counts remain scheduler-dependent); changing benchmark hosts or splicing pre-SwoleSim and SwoleSim instruction-count series.

## Plan

- A writer with clearance and an approved takeover still needs to dispatch `.github/workflows/bench.yml` with `benches=rustls sha2` on the reviewed revision and verify the `instructions` job. The fork cannot dispatch upstream workflows.
- Record the final `just ci` result before closing.
- The local full selection counted all 1,866 rows but exited 1 when writing `metrics.json`. The 1,091,862-byte report exceeded the 1 MiB limit. Track the failure in [bench-metrics-size](/quest/m0/nightly-green/bench-metrics-size.md).

## Closes

- [#1876](https://github.com/kixel-ai/rind/issues/1876)

## Related

- [Speed regressions fail the weekly bench by its second run after they land](/quest/m5/bench/README.md) - weekly bench workflow and gating
