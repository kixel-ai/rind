# [S] Complete Phase 1 outside security audit and cut rind 1.0.0

## Goal

Finish the final `1.0` graduation gate defined in [docs/stability.md](/docs/stability.md#before-10) and `VISION.md` North Star #3 once [audit-prep-and-0-7-0](/quest/m4/audit-prep-and-0-7-0.md) has refreshed the Phase 1 audit scope and shipped the zero-break `0.7.0` minor release:

1. **Remediate Phase 1 audit findings:** Once the maintainer commissions and publishes the Phase 1 third-party security audit report (`## Waiting` below), land fixes with regression and negative tests for every finding.
2. **Publish audit links and cut `rind 1.0.0`:** Link the public audit report from `README.md`, `docs/audit/overview.md`, `docs/stability.md`, and `site/`, activate the `1.0` 6-month security-backport policy in `SECURITY.md`, and cut `rind 1.0.0`—freezing the `1.0` API for [m4/c-abi](/quest/m4/c-abi/README.md).

Non-goals: refreshing `docs/audit/scope.md` or shipping `0.7.0` (completed beforehand in [audit-prep-and-0-7-0](/quest/m4/audit-prep-and-0-7-0.md)), pursuing un-sponsored FIPS 140-3 certification (`VISION.md`), blocking `0.6.0`, or commissioning an audit contract autonomously (strictly a `Maintainer (action):`).

## Plan

Decided 2027-01-01 (maintainer, `/quest-plan` vision backlog audit, superseding the 2026-12-31 decision in [unwedge-rind-0-6-0-release](/quest/m0/unwedge-rind-0-6-0-release.md) not to plan `1.0.0` yet): ✅ track the post-`0.6.0` path to `1.0.0` in `m4`—splitting unblocked preparation ([audit-prep-and-0-7-0](/quest/m4/audit-prep-and-0-7-0.md)) from this audit-gated `1.0.0` release quest so `0.6.0` remains completely uncoupled while `m4/c-abi` has an explicit `1.0.0` gate (rejected: leaving the `0.6.0` → audit → `1.0.0` bridge unowned in `quest/`).

1. Once `## Waiting` clears with the published Phase 1 audit report, triage and fix every reported finding with regression/negative tests (and Lean proof updates where applicable).
2. Link the public audit report in `README.md`, `docs/audit/overview.md`, `docs/stability.md`, and `site/`, confirm `SECURITY.md` reflects the `1.0` backport line, and tag `rind 1.0.0` via the release workflow.
3. Verify `just ci` and `admin/audit` pass cleanly.

## Waiting

- Maintainer (action): commission the Phase 1 third-party security audit of [docs/audit/scope.md](/docs/audit/scope.md) (choosing firm, budget, and commit/tag after [audit-prep-and-0-7-0](/quest/m4/audit-prep-and-0-7-0.md) lands) and publish the final audit report. Check: public audit report URL is live and ready to link from `docs/audit/overview.md`.

## Required

- [Refresh Phase 1 audit scope and ship zero-break rind 0.7.0](/quest/m4/audit-prep-and-0-7-0.md) - refreshes `docs/audit/scope.md` and ships the zero-break `0.7.0` minor release before auditing and tagging `1.0.0`

## Related

- [Proven C ABI, OpenSSL 3 provider, and BoringSSL drop-in](/quest/m4/c-abi/README.md) - builds on the frozen `1.0` API right after hot-tier `✓` and `1.0`
- [The correctness post and rind.kixel.me are announced](/quest/m2/correctness-announcement.md) - precedes the external audit and `1.0` milestone
