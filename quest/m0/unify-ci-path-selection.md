# [S] Unify CI path-selection maps onto one shared source of truth

## Goal

Consolidate the repository's five scattered path-selection maps (`sh/select.sh`, `sh/dispatch.sh`, `sh/select-jobs.sh`, `quest.toml`, and workflow `paths:` filters) onto one shared source of truth with automated drift tests in `sh/test-dispatch.sh`, preventing silent selector drift such as [kixel-ai/rind#2450](https://github.com/kixel-ai/rind/issues/2450).

Non-goals: splitting `admin/prove` into subcommand files (kept deferred to `m4` per the 2026-12-11 ruling in [unify-tools-and-thirdparty](/quest/m4/repo-layout/unify-tools-and-thirdparty.md) and [repo-layout](/quest/m4/repo-layout/README.md) so proof caches are not invalidated twice before `tools/` moves land), or re-scoping CI jobs beyond unifying their path-selection rules.

## Plan

Decided 2026-12-21 (maintainer, `/quest-plan` pre-announcement audit): ✅ keep splitting `admin/prove` deferred to `m4` (`quest/m4/repo-layout/unify-tools-and-thirdparty.md:7,11`) to avoid double proof-cache invalidations, and narrow this `m0` quest strictly to unifying the five duplicated CI path-selection maps (rejected: reversing the `m4` deferral to split `admin/prove` in `m0`).

- Inventory all overlapping path groups across `sh/select.sh`, `sh/dispatch.sh`, `sh/select-jobs.sh`, `quest.toml`, and `.github/workflows/*.yml`.
- Factor shared path lists into one canonical definition (e.g., `sh/paths.sh` or a small manifest consumed by the shell selectors and validated against `quest.toml` and workflow `paths:` by a drift test in `sh/test-dispatch.sh`) so adding a new proof, crate, or script updates every selector in one place or fails CI loudly on drift.
- Preserve existing `admin/prove` cache keys and `admin/lean_dependencies.py` `input_digest` untouched.
- Verify `sh/test-dispatch.sh`, `just check`, and `just ci` (`shell`, `ledger`) pass cleanly.

## Related

- [Unify tools/ and thirdparty/ directories](/quest/m4/repo-layout/unify-tools-and-thirdparty.md) - retains the deferred `admin/prove` split decision until `tools/` moves land
- [Proof checks run fast on pushes and dev, with strict full verification on release gates](/quest/m0/proof-speed/README.md) - overarching proof-pipeline speed epic
