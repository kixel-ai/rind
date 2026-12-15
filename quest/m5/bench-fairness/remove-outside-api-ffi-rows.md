# [S] Remove raw aws-lc-sys C FFI benchmark rows and OUTSIDE_API

## Goal

`rind-bench` benchmarks no raw `aws-lc-sys` C FFI algorithms under the `aws-lc-rs` name, `OUTSIDE_API` is removed, and `admin/bench-report` ignores stale saved raw-FFI rows rather than mislabeling them as public `aws-lc-rs` APIs.

## Plan

Decided 2026-12-15 (maintainer, `/quest-import` for [kixel-ai/rind#2078](https://github.com/kixel-ai/rind/issues/2078)):

- ✅ Remove both XChaCha20-Poly1305 and MD5 raw `aws-lc-sys` rows (dropping direct `aws-lc-sys` from `rind-bench/Cargo.toml`), delete `OUTSIDE_API`, filter stale saved rows in `admin/bench-report`'s `comparable()` with a regression test in `admin/bench-report-test`, and re-render published reports after PRs #2043 and #2054, leaving host remeasurement to `/quest/m5/bench-report-refresh.md` (rejected: keeping weekly MD5 `aws-lc-sys`, stripping/rejecting saved data files directly, or fixing inline now).

Implementation details:

1. **Drop raw `aws-lc-sys` benchmark rows and direct dependency:**
   - Remove `AwsXChaCha`, `aws_seal`, and `xchacha20poly1305::aws_lc_rs` from `rind-bench/benches/xchacha20poly1305.rs` (lines 8–59, 118–125).
   - Remove `md5::aws_lc_rs` from `rind-bench/benches/md5.rs` (lines 19–37).
   - Remove the direct `aws-lc-sys` dev-dependency from `rind-bench/Cargo.toml` (lines 17–18). Leave `ossl_evp` / `openssl-sys` untouched, and keep `CRATES["aws-lc-rs"]` (`admin/bench-report:308`) tracking the transitive `aws-lc-sys` crate version.
2. **Delete `OUTSIDE_API` plumbing:**
   - Delete `OUTSIDE_API` (`admin/bench-report:1536-1540`) and its sole consumer in `comparison_table()` (`admin/bench-report:2660-2662`, `2689-2694`), leaving `UNTIMED` (`admin/bench-report:1542-1547`) intact.
   - Update or replace `test_lacks_only_what_another_library_has_and_flags_outside_api` in `admin/bench-report-test` (`1472-1482`) to match.
3. **Filter stale saved raw-FFI rows in `comparable()`:**
   - In `admin/bench-report`'s `comparable(row, lib)` (`1993-1996`, used by both `times()` for `benchmarks/data/*.json` and `tier_times()` for `benchmarks/data/tiers.json`), filter out `("aws-lc-rs", xchacha20poly1305*)` and `("aws-lc-rs", md5*)` so historical saved entries are ignored rather than silently relabeled as public `aws-lc-rs` APIs. This preserves the distinction between unsupported by the Rust API and supported-but-untimed, keeping `XChaCha20-Poly1305` in `aws-lc-rs`'s `Lacks` column in `README.md` without an `OUTSIDE_API` note.
   - Add a regression test in `admin/bench-report-test` covering stale saved host and tier results containing `aws-lc-rs` `xchacha20poly1305` and `md5` rows (verifying they are ignored in comparisons and `XChaCha20-Poly1305` remains listed under `aws-lc-rs`'s `Lacks`).
4. **Re-render and verify:**
   - Run `admin/bench-report render` to update published outputs (`README.md`, `docs/benchmarks.md`, `benchmarks/overview*.svg`, `benchmarks/report.json`), leaving host remeasurement to `/quest/m5/bench-report-refresh.md`.
   - Confirm `benchmarks/gaps.toml` (`33-36`) remains valid after filtering `xchacha20poly1305` for `aws-lc-rs` (the `chacha20poly1305` rows still trigger the `no AES-NI` / `SSE2` gap).
   - Verify `admin/bench-report render --check`, `admin/bench-report-test`, and `just ci` pass.

## Required

- [Make README/report scoring family-weighted and surface DIT, ML-DSA cache, and HMAC reused-key rows](/quest/m5/bench-fairness/report-scoring-and-disclosures.md) - also edits `admin/bench-report`, `admin/bench-report-test`, and rendered report outputs
- [Fix rind-bench parity bugs and enforce matched swole timing windows](/quest/m5/bench-fairness/harness-parity-and-window-check.md) - also edits `rind-bench/benches/md5.rs` and `admin/bench-report`

## Closes

- [#2078](https://github.com/kixel-ai/rind/issues/2078)

## Related

- [Refresh the benchmark report before rind 0.7.0](/quest/m5/bench-report-refresh.md) - remeasures host benchmark data after raw-FFI rows are removed
