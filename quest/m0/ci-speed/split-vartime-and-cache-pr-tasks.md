# [M] Split vartime by backend and trim just ci

## Goal

Cut local `just ci` CPU burn (**34.0h CPU / 30.2h wall** across 631 runs + **9.0h** standalone `rs-extended`) and merge-queue x86_64 `Build` CPU burn (323 runs/wk) **without dropping a single `vartime` target from the PR/merge gate or weakening `semver`, `drop-listings`, or nightly checks**:

1. **Split `[tests.vartime]` by backend (keeping all 19 targets in `tier = "pr"`!) + split script self-tests:** Keep every single `admin/ct-vartime` target (including `thumbv6m-none-eabi*`, `riscv32imac*`, and `i686*`) in `tier = "pr"` per the 2026-12-30 maintainer decision, but split `[tests.vartime]` by backend so backend-specific assembly edits stop rebuilding unrelated architectures:
   - `vartime-x86_64` (`tier = "pr"`, `cache = true`): `x86_64-unknown-linux-gnu` — triggered by `rind/src/low/x86_64/` + shared `rind/src/` (not `low/aarch64/` or `low/portable/`).
   - `vartime-aarch64` (`tier = "pr"`, `cache = true`): `aarch64-unknown-linux-gnu` — triggered by `rind/src/low/aarch64/` + shared `rind/src/` (not `low/x86_64/` or `low/portable/`).
   - `vartime-portable` (`tier = "pr"`, `cache = true`): the 17 portable/embedded targets (including `x86_64+portable`, `thumbv6m*`, `riscv*`, `i686*`, `arm*`, `powerpc*`, `s390x`, `loongarch64`) — triggered by `rind/src/low/portable/` + shared `rind/src/` (not `low/x86_64/` or `low/aarch64/`).
   - `vartime-test` (`tier = "pr"`, `cache = true`): `admin/ct-vartime-test` — triggered only on `admin/ct-vartime*` (and split `admin/win64-stack-test` into `win64-stack-test` triggered only on `admin/win64-stack*`).
2. **Narrow `deny` / `vet` PR triggers:** Narrow `[tests.deny]` and `[tests.vet]` PR `paths` from `**/Cargo.toml` to `**/Cargo.lock`, `deny.toml`, and `supply-chain/` (keeping nightly `check.yml` as the daily advisory/expiry freshness check), while leaving `drop-listings`, `abi-check`, `win64-stack`, and `bench` unchanged (`sh/affected.py` selects on both `paths` and `inputs`, and `bench` must remain diff-aware so nightly `--all` tolerates lagging `docs/benchmarks.md` snapshots).
3. **Trim `just ci`'s `owed` nightly tasks (`site`, `rs-extended`) so local PRs stop burning CPU on untouched areas:**
   - Remove `site` (`bun install --frozen-lockfile && bun test && bun run build` + crates.io fetches) from `just ci`'s `owed` list unless `site/` itself changed or a tracked file was deleted (nightly `check.yml` and `site-deploy.yml` remain the full site backstop, and `bench-report check` + `ledger check` already validate data on PRs).
   - Split `rs-extended` (`sh/tasks/rs-extended.sh`) so PR-level `just ci` skips the heaviest non-PR substeps—`--cfg=rind_ctgrind` across all adapters and untouched `fuzz/`/`rind-bench/` `--all-targets` builds—leaving full `rs-extended` (`rs-extended-full` or nightly `--all`) to nightly `check.yml` and pre-release. Keep `sh/semver.sh` running on all `rind` source edits so re-exported public types in `mid/`/`low/` (`Aes`, `AesCtr`, `ChaCha20`, `AesKek`, `KeySize`, `Dit`, ML-DSA param sets) are never skipped.

Non-goals: dropping any of the 19 `vartime` targets from `tier = "pr"`, adding broad `inputs` to `drop-listings`/`abi-check`/`win64-stack` (which would widen task selection under `sh/affected.py`), splitting `[tests.bench]` in a way that fails nightly `check.yml --all`, skipping `cargo-semver-checks` on `mid/`/`low/`, or duplicating fixture-only `ledger-test`/`bench-test` ([right-size-pr-tasks-and-test-scope](/quest/m0/ci-speed/right-size-pr-tasks-and-test-scope.md), PR `#3275`).

## Plan

Decided 2027-01-01 (Orchestrator, `/quest-plan` CPU dev-cycle audit): ✅ preserve all 19 `vartime` targets in `tier = "pr"` (per the 2026-12-30 maintainer decision) by splitting into per-backend tasks (`vartime-x86_64`, `vartime-aarch64`, `vartime-portable`, `vartime-test`), split `win64-stack-test`, narrow `deny`/`vet` to `Cargo.lock`, and trim `just ci`'s `site`/`rs-extended` `owed` scope (rejected: moving 16 `vartime` targets to nightly without maintainer sign-off; widening `inputs` on `drop-listings`/`abi-check`/`win64-stack`; splitting `bench` across nightly `--all`; skipping `semver` on `mid/`/`low/`).

Implementation steps:
1. **Split `vartime` by backend and split `win64-stack-test` (`quest.toml`, `sh/tasks/vartime.sh`, `sh/tasks/win64-stack.sh`, `.github/workflows/queue-build.yml`, `sh/test_affected.py`):**
   - Replace `[tests.vartime]` with `[tests.vartime-x86_64]`, `[tests.vartime-aarch64]`, `[tests.vartime-portable]` (all `tier = "pr"`, `cache = true`), and `[tests.vartime-test]` (`tier = "pr"`, `cache = true`, triggered only on `admin/ct-vartime*`, `flake.nix`, `flake.lock`, `sh/subshell.sh`). Verify `rind/src/low/mod.rs` cfg gating so `low/x86_64/` edits only select `vartime-x86_64`, `low/aarch64/` edits only select `vartime-aarch64`, `low/portable/` edits only select `vartime-portable`, and shared `rind/src/` edits (`mid/`, `high/`, `low/generic/`, `low/mod.rs`, `lib.rs`) select all three.
   - Confirm `admin/ct-vartime` validates `admin/ct-vartime.toml` cleanly on target subsets (without false-failing on allowlist entries for other targets) and add a test in `sh/test_affected.py` asserting the union of `vartime-{x86_64,aarch64,portable}` targets exactly equals `admin/ct-vartime`'s `TARGETS`.
   - Update `.github/workflows/queue-build.yml:98`'s `needs_mbx` case match to include `vartime-x86_64`, `vartime-aarch64`, and `vartime-portable`.
   - Split `admin/win64-stack-test` out of `sh/tasks/win64-stack.sh` into `[tests.win64-stack-test]` (`tier = "pr"`, triggered only on `admin/win64-stack*`, `admin/ct-vartime`, `admin/prove_lib/cargo.py`, `flake.nix`, `flake.lock`, `sh/subshell.sh`).
2. **Narrow `deny` / `vet` and trim `sh/ci.sh` `owed` tasks (`quest.toml`, `sh/ci.sh`, `sh/tasks/rs-extended.sh`):**
   - Narrow `[tests.deny]` and `[tests.vet]` `paths` from `**/Cargo.toml` to `**/Cargo.lock`, `deny.toml`, and `supply-chain/`, keeping full nightly `check.yml` coverage for advisory/expiry freshness.
   - Update `sh/ci.sh` so `site` is included in `owed` only when `site/` changed or a tracked file was deleted (still run in full by nightly `check.yml` and `site-deploy.yml`).
   - Split `rs-extended` so PR-owed `rs-extended` keeps `--no-default-features`, `--features zeroize`, `--doc`, and `cargo doc`, while moving `--cfg=rind_ctgrind` across all adapters and untouched `fuzz/`/`rind-bench/` `--all-targets` builds into a nightly `rs-extended-full` task run by `check.yml`.
3. **Verify:**
   - Update `sh/test_affected.py`, `sh/test-dispatch.sh`, and `docs/ci.md`.
   - Measure before/after `just ci` CPU-seconds and wall-seconds on representative `rind/src/low/x86_64/` and `rind/src/mid/` edits, recording the numbers in the PR body, and pass `just ci`.

## Hosts

- linux - runs `ct-vartime`, `win64-stack`, `sh/test_affected.py`, and `just ci`

## Related

- [Fix prove-bytes merge-queue HOL Light rebuilds and scope PR triggers](/quest/m0/ci-speed/fix-prove-bytes-queue-cache-and-scope.md) - companion PR/queue CPU fix
- [Run the ledger and bench self-tests on fixtures alone](/quest/m0/ci-speed/right-size-pr-tasks-and-test-scope.md) - complementary PR task scoping (PR `#3275`)
- [Cache subshell dev environments, add measured light Lean slots, and deduplicate just check](/quest/m0/ci-speed/cache-subshell-env-and-dedup-local-check.md) - companion local dev-loop CPU reduction
