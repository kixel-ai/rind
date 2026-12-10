# m0: immediate priorities

## Goal

The work that cannot wait: security advisories against rind or its
dependencies, a failing `main`, anything that breaks MoQ on a published
rind release, a published adapter that diverges from its upstream's API,
CI and release-gate blockers, and ready velocity work that speeds up builds,
proofs, or agent hosts. Otherwise empty while nothing is urgent.

## Plan

Rescoped 2026-12-10 (maintainer, `/quest-plan` backlog audit): ✅ keep m0 for active breakage, release-gate blockers, and ready velocity work, moving scheduled post-merge measurements (`ci-speed`, `queue-warm-measure`, `queue-mbx-remote-cache`) and externally blocked release-runner legs (`release-aarch32-pi`, `release-s390x-ibm`, `release-checks-speed`) to [m1](/quest/m1/README.md) (rejected: leave all 24 quests in m0; narrow m0 strictly to release blockers before `release-gate` turns on `quest check --release`).
