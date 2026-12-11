# [M] Archive and remove rind-fips, rind-acvp, and rind's FIPS glue

## Goal

The parked, unpublished FIPS 140-3 module (`rind-fips`, `rind-fips/module`), its ACVP harness (`rind-acvp`), `rind`'s `cfg(rind_fips)` / `cfg(rind_fips_break)` build glue, and all FIPS/ACVP fuzzing, CI, and Nix tooling are archived at an annotated git tag `archive/fips` and removed from `main`, with `just ci` and `quest check` passing cleanly.

Non-goals: removing NIST ACVP test vectors under `thirdparty/acvp` that `rind`'s own unit tests verify against.

## Plan

Decided 2026-12-11 (maintainer, `/quest-plan`): ✅ tag `archive/fips` and delete `rind-fips`, `rind-acvp`, `rind`'s FIPS glue, FIPS fuzzing, and ACVP harness CI jobs from `main` until a consumer funds validation (rejected: keeping `rind-fips` and `rind-acvp` parked live on `main` where they add ~20k LOC and build/maintenance drag).

Steps:

- Before deleting any files, create and push an annotated git tag `archive/fips` on the base `main` commit (`git tag -a archive/fips -m "Archive parked rind-fips and rind-acvp before removal from main"` and push `refs/tags/archive/fips`) so the complete FIPS implementation remains recoverable by tag.
- Remove `rind-fips/` (including `rind-fips/module/`) and `rind-acvp/`, and drop them from `Cargo.toml`'s workspace members (plus `Cargo.lock` refresh).
- Remove `rind/src/fips.rs`, `rind/src/fips_rng.rs`, and all `cfg(rind_fips)` / `cfg(rind_fips_break)` gates and `unexpected_cfgs` entries in `rind/` (keeping `rind`'s standard `mid::rng`, `high::hmac_drbg` if ECDSA hedged nonces use it, and `thirdparty/acvp` unit-test vectors).
- Remove `fuzz/fuzzer/fips.rs` and its `fuzz/Cargo.toml`, `.github/workflows/fuzz.yml`, `sh/fuzz-seed.sh`, and `sh/fuzz-replay.sh` entries.
- Remove the `acvp` jobs from `.github/workflows/build.yml` and `.github/workflows/x86-cpu.yml`, `admin/ctgrind`'s `fips` mode, `flake.nix`'s `acvptool` package/patch (and its `UPSTREAM.md` entry), and `rind-fips` / `rind-acvp` handling in `sh/dispatch.sh`, `sh/backends.sh`, `sh/select.sh`, `sh/select-jobs.sh`, `admin/structure`, `admin/audit-scope`, `admin/test-scope`, `admin/coverage`, `supply-chain/config.toml`, and `deny.toml`.
- Update docs (`README.md`, `AUDIT.md`, `AUDIT-SCOPE.md`, `TESTING.md`, `PLATFORMS.md`, `CONTRIBUTING.md`, `site/`). Note: `AGENTS.md` mentions `rind-fips` in two bullets; note the cleanup for maintainer sign-off or keep the PR change explicit per `quest context`'s rule on editing repository rules.
- Update remaining open quests that mention `rind-fips` or `rind-acvp` (`quest/m0/dev-speed/`, `quest/m1/ci-speed.md`, `quest/m1/release-checks-speed.md`, `quest/m2/confidence/oss-fuzz.md`, `quest/m2/repo-layout/`).
- Verify with `just ci` and `quest check`.
