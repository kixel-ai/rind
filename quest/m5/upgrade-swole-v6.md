# [M] Upgrade swole to 0.4+ and support bench report schema v6

## Goal

Upgrade rind's pinned `swole` runner and workspace harness (`flake.nix`, `flake.lock`, `Cargo.toml`, `Cargo.lock`) from `f71ab4f5` (`0.2.0`) to `>= 728e64ee` (`0.4.0+`, including [kixel-ai/swole#535](https://github.com/kixel-ai/swole/pull/535)), migrate `rind-bench/benches/rustls.rs` to `swole` 0.4's explicit `#[bench(self_timed)]` and `Iterations` API, and update `admin/bench-report` and `admin/bench-report-test` to validate and consume `swole bench --report` schema v6 fail-closed:

- Require `schema_version == 6` (v6-only alongside the pin bump — no committed file in `benchmarks/data/` stores raw v4 `times*.report.json` reports; keep no dead dual-schema reader).
- Validate finite positive `clock_resolution_ns`, finite non-negative `clock_overhead_ns`, and finite numeric bounds on both standalone and paired reports; preserve `clock_overhead_ns` alongside `clock_resolution_ns` so `short_per_call_window` (computed by `swole` v6 with `clock_overhead_ns` included) and timing-window metadata remain accurate.
- Keep `inconclusive` distinct from `unchanged` and explicitly gate reference advancement in `pair()` to `change is None or change["verdict"] in ("faster", "unchanged")` (removing the catch-all `else:` hazard at `admin/bench-report:4397-4398`): hold both `base` and any pending `first` on `inconclusive` and `unresolved`, record `inconclusive` separately in `history.json`, and surface it in `slowdowns()`.
- Support v6's new unresolved reasons: `timer_changed` (no ratio or interval fields) and `throughput_changed` (retaining validated diagnostic bounds, alongside `mixed_window` and `short_per_call_window`).

Verified against real v6 standalone and paired `swole bench --report` artifacts, `swole sim` (catching [kixel-ai/swole#533](https://github.com/kixel-ai/swole/pull/533) constant-folded body rejections), `cargo bench --no-run -p rind-bench -p rind-bench-boring`, `sh/dispatch.sh task bench-test`, and `just ci`.

Non-goals: maintaining dual v4/v6 report parsing in `admin/bench-report`, refreshing benchmark measurements in `benchmarks/data/*.json` or `docs/benchmarks.md` tables (owned by [bench-report-refresh](/quest/m5/bench-report-refresh.md); only the pinned `cargo install --rev ... cargo-swole` line at `docs/benchmarks.md:40` moves with the pin), or changing weekly `1.10×` gap thresholds or benchmark runner routing.

## Plan

Decided 2026-12-29 (`/quest-import`, [#3159](https://github.com/kixel-ai/rind/issues/3159)):

- ✅ Pair the `swole` pin bump (`0.2.0` → `0.4.0+`, `>= 728e64ee`) with a v6-only fail-closed `admin/bench-report` upgrade and `rind-bench/benches/rustls.rs` `self_timed` migration in one `[M]` quest (rejected: dual v4/v6 reader without bumping the pin, which leaves dead dual-schema code once bumped because no committed file in `benchmarks/data/` holds raw v4 `times*.report.json` reports; folding into [bench-report-refresh](/quest/m5/bench-report-refresh.md) or [azure-bench-workflow](/quest/m5/azure-bench-workflow.md); bundling into an upstream-updates sweep; shipping as an `[XS]` fix).

Upstream [kixel-ai/swole#535](https://github.com/kixel-ai/swole/pull/535) is already merged (`728e64ee2db2f8cc199a923412e642f9dcf77a55`, `0.4.0`, along with `swole#464`, `#486`, `#487`, `#532`, and `#533`), so no `## Waiting` is needed. Because `swole_release()` (`admin/bench-report:4309-4313`) keys paired reference buckets on `swole`'s package version in `Cargo.lock`, bumping from `0.2.0` to `0.4.0` cleanly opens a fresh `"0.4.0"` bucket in `history.json` without attempting cross-protocol paired builds against older `0.2.0` commits.

Implementation steps:

1. **Bump `swole` runner and workspace harness pins (`flake.nix`, `flake.lock`, `Cargo.toml`, `Cargo.lock`, `docs/benchmarks.md:40`):**
   - Move `swole` in `flake.nix:20-26` and `Cargo.toml:27-29` from `f71ab4f5698518430d13efc46183c6b5597a4a29` (`0.2.0`) to `>= 728e64ee2db2f8cc199a923412e642f9dcf77a55` (`0.4.0+`, using current `swole` `main` if green), and refresh `flake.lock` and `Cargo.lock` (`Cargo.lock:3764-3775`) together so runner and harness stay in lockstep. Also update the pinned `cargo install --rev ... cargo-swole` command at `docs/benchmarks.md:40` (which `pinned_swole()` at `admin/bench-report:3731` renders from `flake.nix`) without refreshing benchmark tables, so non-Nix readers do not install `0.2.0` against the `0.4` harness.
   - Confirm `.github/workflows/bench.yml:98,254-261,416-455` (`swole sim`, `flake.lock` rev lookup, `swole bench --report`, `admin/bench-report results`, and `admin/bench-report pair`) needs no CLI flag adjustments on `swole` 0.4, and check `cargo vet --locked` if transitive dependencies move.
2. **Migrate self-timed benchmarks (`rind-bench/benches/rustls.rs`) and check suites:**
   - Update `rustls_full_handshake_threads` and `rustls_resumed_handshake_threads` (`rind-bench/benches/rustls.rs:543-553`) to `#[bench(self_timed, args = ..., setup = Pool::new)]` per [kixel-ai/swole#464](https://github.com/kixel-ai/swole/pull/464) (`8e320917`).
   - Update `Pool::run` (`rind-bench/benches/rustls.rs:511-528`) off the removed `iterations.get()` method to `swole` 0.4's `Iterations` API (`remaining()`, `split(workers)` / complete consumption on every call including warm-up and 1-iteration calibration), preserving per-completed-handshake wall-time scaling and full-pool worker exercise.
   - Compile all benchmark targets (`cargo bench --no-run -p rind-bench -p rind-bench-boring`) and run `swole sim` over representative suites to catch any `swole#533` constant-folded benchmark bodies or `swole#486`/`#487`/`#532` harness incompatibilities.
3. **Update `admin/bench-report` to validate and consume schema v6 fail-closed:**
   - **`swole_times()` (`admin/bench-report:430-468`), `collect()` (`:1135-1183`), and `load_run()` (`:4241-4265`):** require `schema_version == 6` and `mode == "bench"`; validate finite positive `clock_resolution_ns` and finite non-negative `clock_overhead_ns` (allowing `0` on coarse clocks per `swole` `docs/reference.md:657-689,1578-1657`, rejecting booleans, `NaN`, `inf`, negative, or missing values); verify `head.time.value` is finite; record `clock_overhead_ns` alongside `clock_resolution_ns` in standalone results. In `load_run()`, copy `clock_overhead_ns` into `windows` only when present on the result row (never a bare `r["clock_overhead_ns"]` subscript), because `gate --scheduled` (`:4440`), `gate --previous` (`:4442`), and `weekly` (`:4543`) also load pre-upgrade downloaded `bench-results.json` artifacts whose rows carry `window` and `clock_resolution_ns` without `clock_overhead_ns` (keeping `window_warnings()` at `:3789-3812` intact).
   - **`paired_changes()` (`admin/bench-report:4331-4357`):** require `schema_version == 6`, `mode == "bench"`, matching `base` and `benchmarks.keys()`, finite positive `clock_resolution_ns`, and finite non-negative `clock_overhead_ns`. Validate each benchmark's `change` object fail-closed:
     - `"slower"`, `"faster"`, `"unchanged"`, `"inconclusive"`: require finite positive `value`, `lower`, `upper` (`lower <= value <= upper`) and `unit == "head/base"`.
     - `"unresolved"`: accept reasons `"timer_changed"`, `"mixed_window"`, `"short_per_call_window"` (which `swole` v6 computes using `max(clock_resolution_ns / 0.02, clock_overhead_ns / 0.10)`), and `"throughput_changed"`. For `"timer_changed"`, require no `value`/`lower`/`upper`/`unit` fields; for `"mixed_window"`, `"short_per_call_window"`, and `"throughput_changed"`, require finite positive diagnostic bounds (`value`, `lower`, `upper` with `lower <= value <= upper` and `unit == "head/base"`).
     - Fail loud on any unknown verdict, unknown unresolved reason, or missing/malformed/non-finite field.
   - **`pair()` (`admin/bench-report:4360-4402`) and `slowdowns()` (`:4405-4422`):** remove the catch-all `else:` hazard at `:4397-4398` and dispatch verdicts explicitly:
     - Advance `rows[key] = {"base": head}` only when `change is None` (benchmark absent at `base`) or `change["verdict"] in ("faster", "unchanged")`.
     - On `"inconclusive"`, hold both `base` and any pending `first`, record the row separately under `inconclusive` in `history.json` (with `base`, `ratio`/`value`, `lower`, `upper`), and emit a distinct bullet in `slowdowns()` without counting it as a confirmed slowdown.
     - On `"unresolved"`, continue holding both `base` and any pending `first` and recording under `unresolved` in `history.json`.
     - On `"slower"`, preserve existing first-observation and confirmed slowdown handling.
     - Fail loud on any unexpected verdict so missing or unrecognised evidence can never advance a healthy reference.
4. **Update `admin/bench-report-test` and verify against real v6 runs:**
   - Update v4 fixtures in `admin/bench-report-test:603-662,1745-1848` to schema v6 and add unit tests covering: rejecting v4/wrong schema, invalid/missing/negative/non-finite/bool `clock_resolution_ns` and `clock_overhead_ns`, non-finite or inverted bounds, unknown verdicts/reasons, `timer_changed` without ratio/interval (and rejecting stray ratio/interval fields), `throughput_changed` preserving diagnostic bounds, `inconclusive` holding both `base` and any pending `first` while appearing separately in `history.json` and `slowdowns()`, and `load_run()` accepting a pre-upgrade `bench-results.json` artifact whose `window` rows omit `clock_overhead_ns`.
   - Exercise the real upgraded `swole` binary end-to-end: generate a real v6 standalone `swole bench --report` artifact and feed it to `admin/bench-report results`, run a real paired `swole bench <base> --report` comparison (verifying `paired_changes()` / `pair()` against a real v6 paired report), and run `swole sim` on affected benchmarks (including `rustls`) to verify `swole#533` constant-fold checks.
   - Run `cargo bench --no-run -p rind-bench -p rind-bench-boring`, `sh/dispatch.sh task bench-test`, and `just ci`.

## Hosts

- linux - `swole sim`, Nix devShell updates, `bench-test`, and real v6 standalone/paired report verification run on Linux

## Closes

- [#3159](https://github.com/kixel-ai/rind/issues/3159)

## Related

- [Verify weekly benchmark repeatability on the async runners](/quest/m5/azure-bench-workflow.md) - exercises `bench.yml` and `admin/bench-report pair` / `gate` on scheduled runs
- [Refresh the benchmark report before rind 0.6.0](/quest/m5/bench-report-refresh.md) - runs `admin/bench-report collect` with `swole bench --report` across every report host
- [Triage ten recurring CPU-tier gaps from the December 26 weekly benchmarks](/quest/m5/weekly-bench-dec26-gaps.md) - consumes weekly `admin/bench-report gate` output
- [Respect root cpuset partitions in admin/bench-report](/quest/m0/bench-report-cpuset-partition.md) - sibling `admin/bench-report` change
