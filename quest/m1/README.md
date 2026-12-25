# m1: proof-trust foundations and hot-tier TLS/PQ verification

## Goal

Establish a trustworthy, minimal-TCB `✓` mark (functional correctness + Rust
panic-freedom, with constant time tracked in a separate badge/column) backed
solely by publicly maintained upstream foundations with named human reviewers
plus transitive-hash-pinned, CODEOWNERS-reviewed non-upstream Lean declarations
published verbatim on the website, local reruns of upstream HOL Light proofs
under `✓`, generic `CallDesc` ABI descriptors with satisfiability witnesses,
and audited ISA refinement (`ArmPilot`/Sail on AArch64, `Kraken` on x86_64),
while finishing hot-tier TLS/PQ verification and keeping bi-weekly upstream
security sweeps running.

## Plan

- MoQ coverage finished when MoQ switched in [moq-dev/moq#8250](https://github.com/moq-dev/moq/pull/8250).
- Rescoped 2026-12-22 (maintainer, `/quest-plan` verification-first backlog audit): ✅ move non-verification quests (`cnsa2-announce`, `yank-removed-crates`, `audit-cost`, `release-aarch32-pi`, `release-checks-speed`) to [m4](/quest/m4/README.md) and move parked `proof-feature` to [m3](/quest/m3/README.md) (dropping `fast-unproven-splits.md`; `proof-feature` was later dropped on 2026-12-25), keeping [upstream-updates](/quest/m1/upstream-updates.md) in `m1` for bi-weekly security sweeps (rejected: moving `upstream-updates` to `m4`; leaving non-verification quests in `m1`).
- Prioritizes proof-foundation minimization (`foundations`: statement-level trust, CODEOWNERS + `HUMAN_REVIEWED_FOUNDATIONS`, local upstream HOL Light replays, `CallDesc` generic ABI descriptors collapsed to one audited axiom per arch, `#check_spec_boundary` satisfiability witnesses, per-`✓` audit pages, replay freshness + separate CT badge, Sail/Kraken ISA refinement, `pub const` enum dispatch and monomorphic symmetric APIs retiring `*Dispatch.lean` models, `Core.lean` trimming, `ct_compare_bytes`/fork/peephole deletions, cross-tier theorem decoupling, hot-tier x86_64 SHA-2 Kraken ports, thin Rust hand-models, SIMD-to-assembly, hot-tier spec/ReuseCache prep, and TLS 1.3 assumption discharge) and remaining hot-tier proofs (`rsa-aarch64-end-to-end`; `Rind.Der.*` external grounding is tracked in [spec-grounding](/quest/m2/tcb/spec-grounding/README.md)) directly behind `m0` active breakage and `proof-speed`. Independent external kernels (`kixel-ai/nanoda`, `con-leche`) are independent rechecks rather than foundations.
