# [S] Delete admin/binary-size and replace its fixture compile guard

## Goal

Remove `admin/binary-size`, its lockfiles, its `fixtures` module from local `just ci`, its weekly job in `.github/workflows/bench.yml`, and its rendering in `admin/bench-report` and `BENCHMARKS.md`, eliminating ~75s wall / ~90 CPU-s / 837 MiB peak RSS from every local `just ci` touching `rind` or `rind-rustls`, while keeping a lightweight nightly `cargo check` over `admin/build-cost-fixtures/{rind,rustls}` so the compile-cost fixtures never bit-rot.

Non-goals: removing `admin/build-cost` or `admin/build-cost-fixtures/` (which still measure compile times for `BENCHMARKS.md`).

## Plan

Settled 2026-12-10 (maintainer, `/quest-plan`): ✅ delete `admin/binary-size` completely rather than keeping it weekly or replacing it with an `nm` library-size diff in `just ci` (rejected: keeping `admin/binary-size --json` in weekly `bench.yml`; replacing fixture builds with `nm` on `librind.rlib`).

Measured baseline (2026-12-10):
- `python3 admin/binary-size` (single tree): **37.68s wall, 46.26s CPU, 837 MiB peak RSS**.
- With `--base "$merge_base"` in local `just ci`: ~75s wall / ~90 CPU-s, compiling two `opt=3, cgu=1` release fixtures with a custom `RUSTC_WRAPPER` that bypasses `mbx`, and passing regardless of the delta.

Implementation guidance:
1. Delete `admin/binary-size`, `admin/binary-size-rind.lock`, and `admin/binary-size-rustls.lock`.
2. In `sh/dispatch.sh`, remove `pr` from the `fixtures` module (so local `just ci` never builds release fixtures) and replace `check:fixtures` with two cheap manifest checks running only in nightly `just ci --all`: `cargo check --manifest-path admin/build-cost-fixtures/rind/Cargo.toml` and `cargo check --manifest-path admin/build-cost-fixtures/rustls/Cargo.toml --features rind` (the rustls fixture defines no default provider, so `--features rind` is required), ensuring public API renames cannot break `admin/build-cost` before a minor-release benchmark refresh. Update `sh/test-dispatch.sh` accordingly.
3. Remove the `binary-size` job from `.github/workflows/bench.yml` and remove binary-size ingestion, rendering, and tests from `admin/bench-report`, `admin/bench-report-test`, and `benchmarks/binary-size.json` (if present).
4. Regenerate `BENCHMARKS.md` (and `README.md` if `admin/bench-report render` updates it), remove stale `admin/binary-size` references in `CONTRIBUTING.md`, `site/`, or other docs, and update [quest/m2/speed/aead-key-ops-specialization.md](/quest/m2/speed/aead-key-ops-specialization.md) to measure code-size impact with `nm`/`llvm-size` on the release `rind` / `rind-rustls` targets instead of `admin/binary-size`.
5. Run `just check` and `just ci` (plus `CHECK_MODULES=fixtures just ci --all`) to verify `admin/bench-report-test`, `admin/bench-report render --check`, `sh/test-dispatch.sh`, `sh/alert.sh check`, `quest check`, and `site` link checks all pass.
