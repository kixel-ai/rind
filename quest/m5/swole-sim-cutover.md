# [M] Bump swole past SwoleSim cutover and PROTOCOL 2 / bench --report v4

## Goal

Bump `rind`'s `swole` runner (`flake.nix`) and harness (`Cargo.toml` / `rind-bench/Cargo.toml`) pins together past `kixel-ai/swole#343` (SwoleSim cutover) and `kixel-ai/swole#408` (PROTOCOL 2, `0.2.0`, `bench --report` v4), drop the Valgrind ADX workarounds from `devShells.bench`, count Graviola's non-threaded `rustls` rows under SwoleSim, update `admin/bench-report` and `admin/bench-report-test` to handle `"unresolved"` paired verdicts without treating them as regressions or recoveries, and capture and compare per-row timing windows across competing libraries in benchmark runs.

Non-goals: removing `VALGRIND_BUG_494162` from `admin/ctgrind` or `rind/src/low/x86_64/cpu.rs` (`ctgrind` still runs under Valgrind); counting `rustls_(full|resumed)_handshake_threads[` (threaded handshake instruction counts remain scheduler-dependent); changing benchmark hosts or splicing pre-SwoleSim and SwoleSim instruction-count series; failing CI on cross-library timing-window mismatches.

## Plan

On `3d4650700`, standalone SwoleSim counted all 1,915 non-threaded rows, including the 23 Graviola rustls rows, and wrote 1,120,364 bytes. Quest's [local reader](https://github.com/kixel-ai/quest/blob/171e7cc149a68f086e4b0986830ef347cd0435e7/packages/core/src/core/ci-reports.ts) accepted all 13,405 metrics. [Swole #394](https://github.com/kixel-ai/swole/pull/394) raised the output limit to 8 MiB, superseding two failures at the old 1 MiB limit: the [December 13 run on main](https://github.com/kixel-ai/rind/actions/runs/49067817658) (1,077,128 bytes) and a full local run on Swole `efa189299e` (1,866 rows, 1,091,862 bytes), after which Swole exited 1 without writing `metrics.json`. A writer still needs clearance and an approved takeover to verify the narrowed workflow and hosted ingestion below.

Settled decisions:
- ✅ Fold `#2209` into this SwoleSim cutover for a single `swole` pin bump (rejected: separate follow-up quest, verdicts-only). The original draft PR [kixel-ai/rind#1936](https://github.com/kixel-ai/rind/pull/1936) targeted pre-`#408` rev `efa189299e` and now targets a post-`#408` commit (`>= f71ab4f569`, `swole` `0.2.0`).
- ✅ Warn and annotate cross-library timing-window mismatches visibly (with `reasons`) in the report and weekly summary while retaining raw timing evidence and independent instruction counts, without failing CI (rejected: fail CI).

Upstream context:
- [kixel-ai/swole#343](https://github.com/kixel-ai/swole/pull/343) made SwoleSim the only `sim` backend and deleted swole's Valgrind pin (with maintainer approval there to accept SwoleSim's hardware-dispatched `Ir` as the new baseline series).
- [kixel-ai/swole#408](https://github.com/kixel-ai/swole/pull/408) (landed `f71ab4f569`) ships `PROTOCOL = 2`, `swole` `0.2.0`, `bench --report` `schema_version = 4` (`sim --report` stays `3`), top-level `clock_resolution_ns` (not duplicated on `change`), per-row `windows` (`{"window":"sample"}`, `{"window":"call","reasons":[...]}`, `{"window":"own"}`), and `"verdict": "unresolved"` with `"reason"` (`"mixed_window"` or `"short_per_call_window"`).

Implementation steps:
- **Pin bump (move together):** bump `inputs.swole.url` in `flake.nix` (`flake.lock`) and the `[workspace.dependencies]` `swole` rev in `Cargo.toml` (`Cargo.lock`; `rind-bench/Cargo.toml` inherits `workspace = true`) to the same `kixel-ai/swole` `main` commit `>= f71ab4f569` (`swole` `0.2.0`). Refresh `docs/benchmarks.md`'s pinned `swole` rev via `admin/bench-report` so `[tests.bench]` stays green, and confirm `cargo vet --locked` passes (`supply-chain/config.toml` already sets `audit-as-crates-io = false` for `swole` and `swole-macros`).
- **Drop Valgrind ADX workarounds in `devShells.bench` (`flake.nix`):** remove `env.VALGRIND_BUG_494162 = "1"` and the `grep -qw adx /proc/cpuinfo` `shellHook` from `devShells.bench`. Leave `VALGRIND_BUG_494162` intact in `admin/ctgrind`, `rind/src/low/x86_64/cpu.rs`, and `UPSTREAM.md` ("Valgrind hides ADX from `cpuid`"), where Valgrind is still used for constant-time testing.
- **Workflow & `UNCOUNTED` (`.github/workflows/bench.yml`):**
  - Update the `instructions` job comments from Valgrind to SwoleSim.
  - Run `sh/subshell.sh bench -- swole sim` locally across `rind-bench`'s non-threaded selection to verify every target builds and counts cleanly under SwoleSim without loud failures in setup or baselines.
  - Once Graviola's non-threaded `rustls` rows are verified to emit and count cleanly under SwoleSim, narrow `UNCOUNTED` in `.github/workflows/bench.yml` to exclude only `rustls_(full|resumed)_handshake_threads[` and update the comments there and in `rind-bench/benches/rustls.rs`. Keep threaded handshake rows excluded because scheduler interleaving makes their counts non-deterministic.
  - Schema check: `sim --report` v3 (`skipped_by_valgrind` -> `skipped_by_sim`) and `swole doctor --json` v2 (`valgrind_cpu_features` -> `sim_cpu_features`) have no callers in `rind` today; verify `admin/bench-report` and `sh/bench-select.sh` still work cleanly.
- **Paired `"unresolved"` verdicts (`admin/bench-report`, `admin/bench-report-test`):**
  - Accept `"unresolved"` (with `"reason"`, `"mixed_window"` or `"short_per_call_window"`) in `paired_changes()` instead of failing on verdicts outside `("slower", "faster", "unchanged")`.
  - In `pair()`, hold the prior reference commit without advancing `rows[key]["base"]` when a row's verdict is `"unresolved"`, never count it as a regression or recovery, and record it separately in `history.json` so `slowdowns()` reports unresolved rows in the weekly summary without failing the gate. Note `swole` `0.1.3 -> 0.2.0` automatically starts a fresh release-scoped paired baseline in `history.json` (`swole_release("HEAD")`).
- **Cross-library timing-window comparison (`admin/bench-report`, `admin/bench-report-test`, `.github/workflows/bench.yml`):**
  - Capture `bench --report` v4 on multi-library benchmark runs in `.github/workflows/bench.yml` and `admin/bench-report` (reading top-level `clock_resolution_ns` and per-row `windows`).
  - Compare per-row `windows` across competing implementations for the same operation and size; warn and annotate mismatches visibly (including `reasons`, e.g. `output_drop`) in the rendered report and weekly summary while retaining raw timing evidence and independent instruction counts, without failing CI.
  - Add unit tests in `admin/bench-report-test` covering `"unresolved"` paired verdicts (holding `rows[key]["base"]`, separate weekly reporting) and cross-library window mismatches (including an `output_drop` competitor fixture).
- **Cross-protocol `swole sim main` rollout:** raising `PROTOCOL` from 1 to 2 prevents pairing `swole sim` against a protocol-1 base; use standalone `swole sim` verification on the cutover PR and restore paired comparison once `main` carries protocol 2.
- **Docs & comments:** update `flake.nix`'s `inputs.swole` comment, `CONTRIBUTING.md`'s `swole sim` section, and `TESTING.md`'s scheduled-workflows description of `bench`'s `instructions` job (SwoleSim instead of Valgrind, hardware CPUID paths such as SHA-NI/AVX-512, and updated Graviola/threaded exclusion notes).
- **Verification:**
  - Run `sh/subshell.sh bench -- swole sim` locally on x86_64 Linux over `rustls` (confirming Graviola non-threaded rows count), `sha2` (confirming expected SHA-NI hardware dispatch), and the full non-threaded `instructions` selection.
  - Run `admin/bench-report-test` covering `"unresolved"` verdicts and `bench --report` v4 window-mismatch fixtures.
  - Dispatch `.github/workflows/bench.yml` on the PR branch (narrowed with `-f benches='rustls sha2'` or `-f benchmarks=...`) to verify both the `instructions` job and `bench --report` v4 capture in CI.
  - Run `just ci` locally.
  - After the cutover lands, check the next full scheduled `bench.yml` run on `main`: compare the rows in the uploaded `kixel-metrics` artifact with the full non-threaded selection and confirm Quest ingested every row. The narrowed run on the PR branch cannot verify the full artifact's size.

## Closes

- [#1876](https://github.com/kixel-ai/rind/issues/1876)
- [#2209](https://github.com/kixel-ai/rind/issues/2209)

## Related

- [Speed regressions fail the weekly bench by its second run after they land](/quest/m5/bench/README.md) - weekly bench workflow and gating
