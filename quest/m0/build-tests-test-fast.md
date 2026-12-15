# [S] Run build.yml and cpu-tiers debug test suites under test-fast

## Goal

Run `.github/workflows/build.yml` (`build`, `musl`, `i686-windows`, `ios`) and `sh/cpu-tiers.sh --build-tests` debug test suites under `test-fast` while keeping `cargo build -p rind` at `dev` (`opt-level = 0`) and `.github/workflows/ctgrind.yml` untouched, confirming net wall-time and hosted-hour reductions (compile plus run together) on a dispatched run.

Non-goals: dropping `debug-assertions` or `overflow-checks`, changing `ctgrind.yml` or unoptimized `cargo build -p rind`, or altering selected test inventories.

## Plan

Decided 2026-12-15 (maintainer, `/quest-import` of [kixel-ai/rind#2068](https://github.com/kixel-ai/rind/issues/2068)):
- ✅ Switch all `build.yml` debug test rows and `sh/cpu-tiers.sh --build-tests` to `test-fast` while keeping `cargo build -p rind` at `dev` and `ctgrind.yml` untouched (rejected: canary-only keeping an `opt-level = 0` witness, folding into `release-checks-speed`, or keeping `opt-level = 0` everywhere).

- Pass `--cargo-profile test-fast` to debug `cargo nextest run` commands in `.github/workflows/build.yml` (`build` debug and `--no-default-features`, `musl` debug, `i686-windows` debug) and `sh/cpu-tiers.sh --build-tests` (`sh/cpu-tiers.sh:103`), and `--profile test-fast` to debug `cargo test` commands (`ios` simulator debug and debug doctests in `build`, `musl`, and `i686-windows`).
- Leave `cargo build -p rind` at default `dev` (`opt-level = 0`) and keep `.github/workflows/ctgrind.yml` untouched.
- Dispatch `.github/workflows/build.yml` on the branch and compare compile and execution wall times together against `main` across `i686-windows`, `build (ubuntu-latest, stable)`, `build (windows-latest, stable)`, `musl`, and `ios`, confirming identical test counts and net hosted-hour savings. Update [release-checks-speed](/quest/m1/release-checks-speed.md)'s baseline table only if measured hosted `build.yml` numbers change the documented baseline.

## Closes

- [#2068](https://github.com/kixel-ai/rind/issues/2068)

## Related

- [rind's release checks run in about 20 minutes on our runners](/quest/m1/release-checks-speed.md) - lists `i686-windows` as the release-check critical path
