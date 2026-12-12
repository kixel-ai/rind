# [M] Derive crate/target/tier lists from metadata and deduplicate CI workflows

## Goal

Replace the remaining duplicated adapter regex lists, portable-`RUSTFLAGS`, target, and CPU-tier lists across scripts, `flake.nix`, and `.github/workflows/` with metadata-driven single sources of truth, and extract repeated GitHub Actions setup steps into reusable composite actions without altering what any workflow job runs or invalidating proof cache keys. The `-p` crate lists already come from `[package.metadata.rind] role` through `sh/crates.sh` ([#1852](https://github.com/kixel-ai/rind/pull/1852)).

Non-goals: moving workspace crates or scripts to new directories, modifying `.github/workflows/prove.yml` (whose edits stay consolidated in [unify-tools-and-thirdparty](/quest/m4/repo-layout/unify-tools-and-thirdparty.md) so HOL Light and Lean cache keys invalidate only once), changing what any test or CI job checks (including keeping `site-deploy.yml` build-only), or duplicating [derive-adapter-families](/quest/m0/dev-speed/derive-adapter-families.md).

## Plan

Settled 2026-12-11 (maintainer, `/quest-plan`): ✅ run metadata and CI deduplication immediately without gating on `m0/dev-speed` (rejected: blocking zero-move cleanups on `dev-speed`).

Implementation guidance:

1. **Remaining crate metadata:**
   - Every workspace manifest already declares `[package.metadata.rind] role` (`core`, `adapter`, `binding`, `internal`), and `sh/crates.sh [--except NAME]... [ROLE...] [-- COMMAND...]` lists or runs over the matching `-p` arguments, failing when a role is missing or disagrees with `publish`. Extend that table with capability flags (`nostd = true`, `wasm = true`, `prebuilt = true`, `adapter-api = ...`) and teach `sh/crates.sh` to select on them.
   - Replace the hardcoded adapter regex and `-p` lists in `sh/dispatch.sh` (`nostd`, `adapters`, and the wasm check's hand-picked crates), `admin/prebuilt-deps`, and `admin/scan-license` with those queries.
2. **Centralize shared flags, targets, and CPU tiers:**
   - Define portable `RUSTFLAGS` (`--cfg rind_portable --cfg curve25519_dalek_backend="serial"`, currently repeated in 8 files) in one shared helper sourced/read by scripts and workflows.
   - Define CPU feature denial tiers once (currently defined separately in `sh/cpu-tiers.sh`, `sh/fuzz-replay.sh`, `.github/workflows/ctgrind.yml`, and `.github/workflows/bench.yml`).
   - Store the `ct-vartime` target list in one manifest read by `admin/ct-vartime`, `sh/dispatch.sh`, and `flake.nix` (`devShells.ct-vartime` only — verify `devShells.<sys>.{hol-light,prove}.drvPath` stays unchanged).
3. **Deduplicate `.github/workflows/` via composite actions:**
   - Extract composite actions under `.github/actions/` for SDE AppArmor sysctl across the 4 non-proof workflows (`coverage.yml`, `ctgrind.yml`, `fuzz.yml`, `x86-cpu.yml` — **leave `.github/workflows/prove.yml`'s 1-line AppArmor step inline** so `admin/prove:820`'s `result_files` hash stays intact and no extra proof rerun or unhashed action drift occurs), `armhf` cross-apt setup (`bench.yml`, `ctgrind.yml`, `fuzz.yml`), and pinned `cargo-nextest` install (6 occurrences across `build.yml`, `ctgrind.yml`, `sanitizers.yml`).
   - Keep `site-deploy.yml` strictly build-only (if sharing with `sh/site.sh`, expose a `build` subcommand rather than running unit/browser tests on release-triggered deploys).
4. **Validation:** run `just check`, `just ci`, `sh/test-dispatch.sh`, `sh/pins.sh`, `actionlint`, `cargo vet --locked`, and confirm `.github/workflows/prove.yml` and `devShells.<sys>.{hol-light,prove}.drvPath` are untouched.
