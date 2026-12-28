# m1: proof-trust foundations and hot-tier TLS/PQ verification

## Goal

Establish a trustworthy, minimal-TCB `✓` mark (functional correctness + Rust
panic-freedom, with constant time tracked in a separate badge/column) backed
solely by publicly maintained upstream foundations with named human reviewers
plus transitive-hash-pinned, maintainer-signed non-upstream Lean declarations
published verbatim on the website, local reruns of upstream HOL Light proofs
under `✓`, generic `CallDesc` ABI descriptors with satisfiability witnesses,
and audited ISA refinement (`ArmPilot`/Sail on AArch64, `Kraken` on x86_64),
while finishing hot-tier TLS/PQ verification and keeping bi-weekly upstream
security sweeps running.

## Plan

- MoQ coverage finished when MoQ switched in [moq-dev/moq#8250](https://github.com/moq-dev/moq/pull/8250).
- Rescoped 2026-12-22 (maintainer, `/quest-plan` verification-first backlog audit): ✅ move non-verification quests (`cnsa2-announce`, `yank-removed-crates`, `audit-cost`, `release-aarch32-pi`, `release-checks-speed`) to [m4](/quest/m4/README.md) and parked `proof-feature` (later dropped on 2026-12-25), keeping [upstream-updates](/quest/m1/upstream-updates.md) in `m1` for bi-weekly security sweeps (rejected: moving `upstream-updates` to `m4`; leaving non-verification quests in `m1`).
- Amended 2026-12-27 (maintainer, `/quest-plan` first-principles audit): ✅ keep `m1` focused on hot-tier `x86_64` and `aarch64` proof-trust foundations and maintainer foundation sign-off ([maintainer-review-current-checkmarks](/quest/m1/foundations/maintainer-review-current-checkmarks.md), [maintainer-review-tiny-foundations](/quest/m1/foundations/maintainer-review-tiny-foundations.md)), right behind `m0`'s [scope-diet](/quest/m0/scope-diet/README.md), README positioning fix, and proof/CI/test speedups, while retiring `m3` cold-tier proofs and gating `m2/verified` post-foundation expansion on signing the first batch. External kernels (`kixel-ai/nanoda`, `con-leche`) are retired until foundations are signed.
- Prioritizes proof-foundation minimization (`foundations`: statement-level trust, maintainer signatures in `HUMAN_REVIEWED_FOUNDATIONS`, local upstream HOL Light replays, `CallDesc` generic ABI descriptors collapsed to one audited axiom per arch, `#check_spec_boundary` satisfiability witnesses, per-`✓` audit pages, replay freshness + separate CT badge, Sail/Kraken ISA refinement, `pub const` enum dispatch and monomorphic symmetric APIs retiring `*Dispatch.lean` models, `Core.lean` trimming, cross-tier theorem decoupling, hot-tier x86_64 SHA-2 Kraken ports, thin Rust hand-models, SIMD-to-assembly, hot-tier spec/ReuseCache prep, and TLS 1.3 assumption discharge) and remaining hot-tier proofs (`rsa-aarch64-end-to-end`; `Rind.Der.*` external grounding is tracked in [spec-grounding](/quest/m2/tcb/spec-grounding/README.md)) directly behind `m0` active breakage and `proof-speed`. Independent external kernels (`kixel-ai/nanoda`, `con-leche`) are independent rechecks rather than foundations.
