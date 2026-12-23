# m0: immediate priorities

## Goal

The work that cannot wait: security advisories against rind or its
dependencies, a failing `main`, anything that breaks MoQ on a published
rind release, a published adapter that diverges from its upstream's API,
and ready formal-verification velocity work (`proof-speed`). Otherwise empty while nothing is urgent.

## Plan

Rescoped 2026-12-22 (maintainer, `/quest-plan` verification-first backlog audit): ✅ move externally blocked CI/release epics (`dev-speed`, `nightly-green`, `release-checks`) and non-verification CI measurements to [m4](/quest/m4/README.md), promote [lake-on-demand-cache](/quest/m0/proof-speed/lake-on-demand-cache.md) into `m0/proof-speed/`, and keep `m0` strictly for active breakage and formal-verification velocity (rejected: keeping `release-checks` in `m0`; leaving `m0` untouched). When [release-gate](/quest/m4/release-checks/release-gate.md) enables `quest check --release`, any remaining non-release-blocking velocity quests move to `m1` (verification) or `m4` (non-verification) so `m0` gates releases on release blockers alone.
