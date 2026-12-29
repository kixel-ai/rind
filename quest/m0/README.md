# m0: immediate priorities

## Goal

The work that cannot wait: security advisories against rind or its
dependencies, a failing `main`, anything that breaks MoQ on a published
rind release, a published adapter that diverges from its upstream's API,
immediate `README.md` accuracy cleanup ([readme-positioning-and-checked-claims](/quest/m0/readme-positioning-and-checked-claims.md)),
scope-reduction cuts ([scope-diet](/quest/m0/scope-diet/README.md)),
ready formal-verification velocity and ergonomics work (`proof-speed`, `proof-ergonomics`), active CI/test flake, cost, cache, and queue cleanup (`ci-diet`, `ci-speed`, `test-diet`), and rind's side of the
shared release pilot (`release-gate`). Otherwise empty while nothing is urgent.

## Plan

Rescoped 2026-12-22 (maintainer, `/quest-plan` verification-first backlog audit): ✅ move externally blocked CI/release epics (`dev-speed`, `nightly-green`, `release-checks`) and non-verification CI measurements to [m4](/quest/m4/README.md), promote [lake-on-demand-cache](/quest/m0/proof-speed/lake-on-demand-cache.md) into `m0/proof-speed/`, and keep `m0` strictly for active breakage and formal-verification velocity (rejected: keeping `release-checks` in `m0`; leaving `m0` untouched).

Amended 2026-12-23 (maintainer, answering [kixel-ai/quest#2198](https://github.com/kixel-ai/quest/pull/2198)): ✅ raise `one-nightly` (done: [`nightly.yml`](/.github/workflows/nightly.yml)), ahead of proof work, and [release-gate](/quest/m0/release-gate.md) from `m4`, since the shared release pilot needs both (rejected: leaving both in `m4`). Milestones gate no release, so an open quest here never holds one.

Amended 2026-12-27 (maintainer, `/quest-plan` first-principles audit): ✅ keep rind's full hot-tier verification strategy (do not pivot to an unproven 1.0), promote [readme-positioning-and-checked-claims](/quest/m0/readme-positioning-and-checked-claims.md) and [test-diet](/quest/m0/test-diet/README.md) from `m4` into `m0`, add [scope-diet](/quest/m0/scope-diet/README.md) cutting `armv7` assembly + AArch32 HOL Light + Pi CI (`native-armv7-and-android-arm`, `armv7-bench-pi`, keeping 64-bit `aarch64-linux-android` runtime testing and `armv6` `ctgrind`), ESP32-S3/Xtensa-only custom code & proofs (refusing `target_arch = "xtensa"` at compile time while preserving shared 32-bit portable routines/proofs), Windows Charon/Aeneas forks, aarch64 8-way AES-192-GCM custom assembly/192-only proofs, and `con-leche`/forked `nanoda` until foundations are signed, retire `m3` cold-tier proof quests (moving hot-tier ML-DSA spec grounding to [m2/tcb/spec-grounding/ml-dsa](/quest/m2/tcb/spec-grounding/ml-dsa.md) and hot-tier x86_64 AES-NI CBC/CTR to [m2/verified/x86-aes](/quest/m2/verified/x86-aes.md)), and gate `m2/verified` post-foundation proof expansion on signing the live `✓` batch (completed in [#3194](https://github.com/kixel-ai/rind/pull/3194)) (rejected: abandoning full hot-tier verification; prioritizing 1.0 API/adoption ahead of proofs; deleting `verified-garbage` wholesale; leaving cold-tier and external-kernel sprawl intact).

Amended 2026-12-29 (maintainer, `/quest-plan` vision/agents audit): ✅ close completed `maintainer-review-current-checkmarks` (unblocking `m2/verified/` after [#3194](https://github.com/kixel-ai/rind/pull/3194)), add [foundation-signature-gate](/quest/m0/foundation-signature-gate.md) (deleting dead `AWAITING_HUMAN_REVIEW` code and enforcing offline cryptographic maintainer signatures), [ct-pr-and-nightly-gate](/quest/m0/ct-pr-and-nightly-gate.md), [queue-scoped-lean-gate](/quest/m0/proof-speed/queue-scoped-lean-gate.md), and three [scope-diet](/quest/m0/scope-diet/README.md) quests ([delete-second-source-badge](/quest/m0/scope-diet/delete-second-source-badge.md), [rind-ring-panic-lints-and-oracle-manifest](/quest/m0/scope-diet/rind-ring-panic-lints-and-oracle-manifest.md), [prune-admin-tooling](/quest/m0/scope-diet/prune-admin-tooling.md)), plus Phase 2 [proven-c-abi-and-openssl-dropin](/quest/m4/proven-c-abi-and-openssl-dropin.md) in `m4`.
