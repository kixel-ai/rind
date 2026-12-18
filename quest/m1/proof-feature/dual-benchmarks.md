# [M] Benchmark proof and non-proof builds side-by-side in rind-bench and site

## Goal

Benchmark both `rind` without `proof` (`!proof`, the shipped default during `m1`) and `rind` with `feature = "proof"` (foundation-proven `✓` paths) in `rind-bench`, `admin/bench-report`, `docs/benchmarks.md`, and `site/`, so reports honestly show the exact speed gap that proving each fast path closes.

Non-goals: changing `proof` defaultness or flipping which series owns the `rind` baseline name before cutover ([proof-default-cutover](/quest/m3/proof-default-cutover.md)), or dropping any existing competitor library column.

## Plan

Decided 2026-12-16 (maintainer, `/quest-plan`): ✅ benchmark **both** `proof` and `!proof` builds in `rind-bench` and `docs/benchmarks.md` / `site/` so the report tracks the exact speed gap proving each fast path closes (rejected: benchmarking only `proof` in headline tables; keeping headline tables on `!proof` with `proof` secondary).

- **Separate Cargo invocations (no workspace-member feature leak):**
  - Because Cargo unifies features across all workspace members during `--workspace` builds (`sh/select.sh`, `sh/cpu-tiers.sh`), do **not** add a `rind-bench-proof` workspace member that unconditionally enables `rind/proof` (that would unify `proof` ON across `rind-ring`, `rind-aws-lc-rs`, and `rind-str0m`).
  - Instead, gate `rind-bench`'s unproven benchmark modules/dependencies (including `rind-rustls` while excluded under `proof`) cleanly behind `#[cfg(not(feature = "proof"))]` (via a forwarded `proof = ["rind/proof"]` feature on `rind-bench`) and run two separate invocations: plain `cargo bench -p rind-bench` for the default `!proof` series and `cargo bench -p rind-bench --features proof` for the `proof` series.
  - Operations excluded at compile time under `feature = "proof"` simply emit no `proof` row (rendering as `-` until proven), while `!proof` continues timing every operation.
- **Series naming, report, SVG, and site updates:**
  - Keep `rind` as the series name for the shipped default (`!proof`) build during `m1` and record the opt-in verified series as `rind-proof`, preserving `admin/bench-report`'s gap checks against `benchmarks/gaps.toml` and continuity with committed `benchmarks/data/*.json` until [proof-default-cutover](/quest/m3/proof-default-cutover.md) flips `rind` to `proof` and moves `!proof` to `rind-fast`.
  - Update `admin/bench-report`, `admin/bench-report-test`, `benchmarks/verified.toml`, `docs/benchmarks.md`, and `site/src/lib/benchmarks.ts` / `site/src/components/` to display both `rind` and `rind-proof` cleanly without breaking `swole` data loading or overview charts.
  - Ensure `admin/bench-report` verifies that every timed `rind-proof` operation carries a foundation-`✓` mark (failing if an unproven or `?` row ever sneaks into the `proof` series).
- `proof` compiles the same code as the default build and only hides unproven operations, so until [fast-unproven-splits](/quest/m1/proof-feature/fast-unproven-splits.md) lands a split both series time identical code for each admitted operation.
- **Validation:** run `just ci`, `admin/bench-report-test`, site build/check (`site/scripts/check.ts`), and local `swole` smoke benchmarks covering both plain and `--features proof` invocations of `rind-bench`.
