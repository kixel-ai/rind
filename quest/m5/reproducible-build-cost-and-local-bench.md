# [M] Populate clean-runner build-cost benchmarks and add local benchmark runner

## Goal

Make Rind's compile-time, binary-size, and performance comparisons transparent and reproducible for external evaluators:

- Pin every fixture under `admin/build-cost-fixtures/` with a committed `Cargo.lock`, sync drifted crate versions (`libcrux`), add a minimal `rind` feature fixture, and measure `.text`/`.rodata`/stripped bytes, cold compile time, CPU seconds, peak RSS, transitive crate count, and non-`rustc` build tools.
- Populate real cold compile-time and binary-size data via a dedicated clean-runner GitHub Actions workflow (`ubuntu-24.04` x86_64 and `ubuntu-24.04-arm` aarch64) imported into `benchmarks/data/build-cost.json` — ending the `"No host has measured build cost yet."` / `not measured` gaps across `docs/benchmarks.md`, `README.md`, and `rind.kixel.me` without un-reserving the six shared benchmark hosts.
- Align `COMPARED` in `admin/bench-report` to include `libcrux` and `graviola`, and surface host background load (`other_busy_cpus_during_run`) and sample dispersion/IQR in `docs/benchmarks.md` host headers.
- Provide a single-command `admin/bench-report local` (+ `just bench-local`) runner for external developers on x86_64/aarch64 Linux and macOS without requiring Nix.

Non-goals: running full primitive benchmark sweeps on shared GitHub runners, rewriting `README.md` positioning prose (handled by [readme-positioning-and-checked-claims](/quest/m4/readme-positioning-and-checked-claims.md)), or refreshing the six hardware hosts' primitive snapshots (handled by [bench-report-refresh](/quest/m5/bench-report-refresh.md)).

## Plan

Decided 2026-12-25 (maintainer, `/quest-plan` positioning/DX audit): ✅ run timed cold compile-time and binary-size benchmarks on dedicated clean GitHub Actions runners (`ubuntu-24.04` x86_64 and `ubuntu-24.04-arm` aarch64, manual + pre-release) and import their output into `benchmarks/data/build-cost.json`, while the six shared `reserve: True` benchmark hosts keep `--shared` size and build-tool checks (rejected: running 2-core reserved builds on shared hosts; dropping cold compile-time timings).

Note: `admin/bench-report` is protected by `.github/CODEOWNERS`, so this PR requires `@kixelated` approval before queueing (`CONTRIBUTING.md#signed-foundations`). [shard-lean-proofs-and-decouple-derived-docs](/quest/m0/proof-ergonomics/shard-lean-proofs-and-decouple-derived-docs.md) decouples `docs/benchmarks.md` from ordinary proof PRs while keeping it committed and refreshed on benchmark/build-cost/release refreshes.

Implementation scope:

1. **Pin and extend `admin/build-cost` and `admin/build-cost-fixtures/`:**
   - Commit a `Cargo.lock` for each fixture under `admin/build-cost-fixtures/` so `admin/build-cost` runs offline/reproducibly with `--locked` instead of regenerating unpinned lockfiles on the fly (keeping lockfiles updated via a helper mode when bumping).
   - Sync `admin/build-cost-fixtures/libcrux/Cargo.toml` with `rind-bench/Cargo.toml` (replacing drifted `libcrux-aesgcm = "0.0.8"` with current `libcrux-aes` / `libcrux-*` crates), and add a `rind-minimal` fixture (`default-features = false` or symmetric-only features once additive features land) alongside default `rind`.
   - Extend `admin/build-cost` output to record ELF/Mach-O section sizes (`.text`, `.rodata`, stripped binary bytes via `llvm-size`/`size` or `objdump`/`readelf`), cold wall time (median and min/max across repeated clean `target/` runs when not `--shared`), user+sys CPU seconds, peak RSS, transitive Cargo package count, and required non-`rustc` build tools (C compiler, CMake, Go, NASM, Perl, bindgen).
2. **Dedicated clean-runner workflow (`.github/workflows/build-cost.yml`) and `benchmarks/data/build-cost.json`:**
   - Add a read-only workflow (`permissions: contents: read`, triggered by `workflow_dispatch` and callable before minor releases) with a two-job matrix on `ubuntu-24.04` (`x86_64`) and `ubuntu-24.04-arm` (`aarch64`). Each job runs `admin/build-cost` on an unloaded runner and uploads `build-cost-{x86_64,aarch64}.json` as a workflow artifact.
   - Extend `admin/bench-report` with an import path (e.g. `admin/bench-report import-build-cost <files...>`) that merges the clean-runner JSON into `benchmarks/data/build-cost.json`, and teach `admin/bench-report render` to read `benchmarks/data/build-cost.json` (falling back cleanly to per-host `--shared` size/tool fields where present) so `docs/benchmarks.md#build-cost`, `site/`, and `README.md`'s build-cost summary block render real cold compile times, peak RSS, binary section sizes, and build-tool counts instead of `"No host has measured build cost yet."` / `not measured`.
   - Keep `HOSTS` `"reserve": True` (`shared=True`) untouched on the six shared hardware hosts so primitive benchmarks never lose isolation.
3. **Comparison parity and host-load/dispersion transparency (`admin/bench-report`):**
   - Add `libcrux` and `graviola` to `COMPARED` in `admin/bench-report` so the *"Build tools, algorithms and proof coverage"* summary table covers the same libraries as the benchmark tables.
   - Render `other_busy_cpus_during_run` (highlighting busy hosts such as `azure-x64` when load exceeded a quiet threshold) and per-host measurement dispersion/IQR summary in `docs/benchmarks.md` host headers so readers can judge measurement noise directly.
4. **External single-command local benchmark runner (`admin/bench-report local` + `just bench-local`):**
   - Add `admin/bench-report local` (exposed via `just bench-local`) for external developers on x86_64/aarch64 Linux and macOS without Nix:
     - `--quick` (default): TLS 1.3 core primitives + ML-KEM-768 / ML-DSA-65 subset; `--full`: full `rind-bench` suite; optional `--build-cost` to run `admin/build-cost` locally.
     - Detect available system C libraries (OpenSSL, BoringSSL/CMake/Go) up front and cleanly skip only the missing C benchmark targets with an explicit note (unless `--strict` is passed, which fails loud).
     - Print a clean, paste-ready Markdown table recording CPU model, OS, `rustc --version`, `[profile.bench]` LTO mode, and median + IQR timings.
5. **Verify:**
   - Add unit tests in `admin/bench-report-test` covering `build-cost.json` ingestion, `COMPARED` rendering with `libcrux`/`graviola`, host-load/IQR header formatting, and `local` mode target detection/flag handling.
   - Exercise `admin/build-cost` locally on a subset and run `just ci` (`bench`, `bench-test`, `site`, `shell`, `audit`).

## Related

- [Shard benchmarks/lean-proofs.json and decouple committed ledger and benchmark markdown](/quest/m0/proof-ergonomics/shard-lean-proofs-and-decouple-derived-docs.md) - decouples `docs/benchmarks.md` from proof PRs while keeping it refreshed on benchmark/build-cost/release runs
- [Refresh the benchmark report before rind 0.7.0](/quest/m5/bench-report-refresh.md) - runs the pre-release refresh that populates updated primitive and build-cost data
- [Tighten README first-screen positioning and auto-generate benchmark and proof highlights](/quest/m4/readme-positioning-and-checked-claims.md) - renders the compact Build Cost summary block in `README.md` from `benchmarks/data/build-cost.json`
- [Route weekly Azure benchmark runs to dedicated runners](/quest/m5/azure-bench-workflow.md) - reduces background CPU load on Azure primitive benchmark runs
