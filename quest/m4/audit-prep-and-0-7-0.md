# [S] Refresh Phase 1 audit scope and ship zero-break rind 0.7.0

## Goal

Complete the pre-audit preparation gates required by [docs/stability.md](/docs/stability.md#before-10) after `rind 0.6.0` and hot-tier verification land, without blocking on the external audit report:

1. **Refresh audit scope & overview:** Run `admin/audit-scope table` and update [docs/audit/scope.md](/docs/audit/scope.md) and [docs/audit/overview.md](/docs/audit/overview.md) for the settled post-`0.6.0` monomorphic API, post-`#3224` allowlisted-axiom + footnote `¹–⁶` trust base, and post-`m1`/`m2` hot-tier proof inventory so an external auditor has an exact, reproducible commit and file/LOC inventory.
2. **Ship zero-break minor release (`0.7.0`):** Cut a full `rind 0.7.0` minor release with zero breaking API changes (zero `!` commits accepted by `sh/semver.sh` against `0.6.0`), confirming API stability across downstream callers (`moq`, `web-transport`, `kodecs`, and all eight published adapters).

Non-goals: commissioning or waiting on the third-party Phase 1 security audit report or tagging `1.0.0` (tracked in [one-dot-zero-and-audit](/quest/m4/one-dot-zero-and-audit.md)), or pursuing un-sponsored FIPS 140-3 certification (`VISION.md`).

## Plan

Decided 2027-01-01 (maintainer, `/quest-plan` vision backlog audit): ✅ split audit-scope refresh and the zero-break `0.7.0` minor release out of [one-dot-zero-and-audit](/quest/m4/one-dot-zero-and-audit.md) so preparation runs as soon as `0.6.0` and `m2/verified` land instead of being deadlocked behind `one-dot-zero-and-audit.md`'s `## Waiting` on the published audit report.

1. Run `admin/audit-scope table` and update `docs/audit/scope.md` and `docs/audit/overview.md` to match the exact post-`0.6.0`/post-`m2` Phase 1 hand-written LOC, TCB inventory, and reproducible verification commands.
2. Verify zero breaking API changes since `0.6.0` (`sh/semver.sh` clean) and ship `rind 0.7.0` via the normal release workflow.
3. Verify `just ci` and `admin/audit` pass cleanly.

## Required

- [Gate and ship rind 0.6.0 as the settled pre-1.0 API release](/quest/m0/unwedge-rind-0-6-0-release.md) - ships the settled pre-1.0 monomorphic API surface first
- [Every rind path is proven, with the smallest trust base](/quest/m2/verified/README.md) - completes hot-tier `x86_64` and `aarch64` verification before freezing the Phase 1 audit scope

## Related

- [Complete Phase 1 outside security audit and cut rind 1.0.0](/quest/m4/one-dot-zero-and-audit.md) - consumes this audit scope and `0.7.0` line once the external audit finishes
