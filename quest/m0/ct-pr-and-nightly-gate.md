# [M] Promote deterministic CT checks and secret-path coverage off weekly-only

## Goal

Close the 7-day Saturday-only constant-time blind spot in `.github/workflows/weekly.yml` so secret-dependent branches or uncovered secret-handling paths are caught on PRs and nightly runs rather than days after merge:

- Add a PR-tier manifest guard in `admin/` (wired into `quest.toml`) verifying that every secret-handling `rind` primitive family has registered constant-time coverage in `benchmarks/constant-time.toml` and `admin/constant_time.py` (`ct_binsec_*`, `ctgrind`, `ct_sde`/`ct_qemu`, or an audited CT proof), failing loud if a new secret-handling module or primitive lands uncovered.
- Promote fast Linux `x86_64` and `aarch64` `admin/ct-binsec` and release `admin/ctgrind` suites from Saturday-only `weekly.yml` into `nightly.yml` (beside `vartime`), and run affected-family `ct-binsec` / `ctgrind` checks in `just ci` / `queue-build.yml` when measured warm per-family runtime fits the PR queue budget, while keeping slower multi-arch / SDE / QEMU matrices in `weekly.yml`.

Non-goals: weakening `weekly.yml`'s full `ctgrind.yml` matrix (`x86_64-sde`, `aarch64-qemu`, `portable-qemu`, `armv6`, `thumbv6m`), removing `admin/check-vg-traces`, or running noisy statistical timing (`dudect`/Marvin) in CI.

## Plan

Decided 2026-12-29 (maintainer, `/quest-plan` vision/agents audit): ✅ promote deterministic CT checks (`ct-binsec` / `ctgrind` affected families + a PR-tier secret-path coverage manifest) off weekly-only into PR/nightly (rejected: leaving all dynamic/symbolic CT checks Saturday-only and keeping `AGENTS.md`'s new-path CT rule prose-only).

Implementation steps:

1. **Mechanical secret-path CT coverage manifest (`admin/constant_time.py`, `admin/test-scope.toml`, `quest.toml`):**
   - Cross-check every exported secret-handling primitive family in `rind/src/{high,aead}` (matching `admin/test-scope.toml` families) against `admin/constant_time.py`'s `CHECKS`/`PUBLIC` tables and `benchmarks/constant-time.toml` so no new secret-handling primitive can land without a live `ct_binsec_*` or `ctgrind` harness (and `ct_sde`/`ct_qemu` or audited CT proof for assembly paths BINSEC cannot decode).
   - Wire the fast offline check into PR-tier `quest.toml` (`[tests.vg-traces]` or a dedicated `[tests.ct-coverage]` task) and add a negative test in `admin/` proving an uncovered secret-handling family or missing harness fails CI.
2. **Promote Linux `ct-binsec` and release `ctgrind` off weekly-only:**
   - Measure per-family and full-suite wall times for `admin/ct-binsec` and release `admin/ctgrind` on `azure-x64` and `azure-arm`.
   - Split `.github/workflows/ctgrind.yml` with a `tier: nightly | weekly | full` input (matching `build.yml` and `sanitizers.yml`): run native Linux `x86_64` + `aarch64` `binsec` and `ctgrind` (`build` / release) in `nightly.yml` (and `release-checks.yml` when [release-gate](/quest/m0/release-gate.md) cuts over), keeping `x86_64-sde`, `*-qemu`, `armv6`, and `thumbv6m` in `weekly.yml`.
   - If affected-family `admin/ct-binsec` runs under ~2 min warm on `azure-x64`, wire a scoped affected-family PR check in `quest.toml` for diffs touching `rind/src/low/` or secret-handling `mid/`/`high/` files; otherwise document the measurement in the PR and rely on the PR coverage manifest + nightly enforcement.
3. **Validate and update docs:**
   - Verify `sh/test_nightly.py`, `sh/select-jobs.sh --check`, `sh/test_affected.py`, and `just ci`, and update `CONTRIBUTING.md` and `docs/audit/overview.md`.

## Hosts

- linux - measures `admin/ct-binsec` and `admin/ctgrind` wall times on Linux (`azure-x64` and `azure-arm`)

## Related

- [Gate stable with release-checks.yml and publish from it daily](/quest/m0/release-gate.md) - release gating inherits `nightly.yml` suite additions
- [Cut non-proof scheduled CI minutes in half without losing crypto or CT signal](/quest/m0/ci-diet/README.md) - coordinates scheduled workflow runner budgets
