# rind questline

## Goal

Keep rind's living work organized as visible, versioned quests, grouped into
milestones ordered by priority.

## Plan

m0 holds urgent fixes, credibility/scope cuts, and ready formal-verification velocity work: security advisories, broken CI,
anything that breaks MoQ on a published rind, a published adapter that diverges
from its upstream, immediate `README.md` positioning cleanup ([readme-positioning-and-checked-claims](/quest/m0/readme-positioning-and-checked-claims.md)),
pruning cold-tier/MCU/Windows-proof/AES-192-GCM/external-kernel bloat ([scope-diet](/quest/m0/scope-diet/README.md)),
ready work that speeds up proofs and trims CI/test drag (`proof-speed`, `proof-ergonomics`, `ci-diet`, `ci-speed`, `test-diet`), and rind's side of the
shared release pilot (`release-gate`). m1 holds hot-tier proof-trust
foundations (minimizing untrusted Lean LOC, publicly maintained upstream
foundations with named human reviewers, hash-pinned maintainer approval for
every non-upstream declaration reached by `✓`, local upstream HOL Light replays,
ArmPilot/Sail and Kraken ISA refinement, generic `CallDesc` ABI descriptors,
satisfiability witnesses, and TLS 1.3 assumption discharge), remaining m1
hot-tier proofs, and bi-weekly upstream security sweeps. m2 holds the remaining
hot-tier proofs (gated on the maintainer signing the first foundation batch and
measuring review cost), mechanical axiom generation, deeper TCB hardening (spec
grounding, Rust panic freedom), and the correctness announcement. Cold-tier
proof quests (`m3`) were retired on 2026-12-27 so verification stays focused on
hot-tier `x86_64` and `aarch64`. m4 holds externally blocked CI/release
automation, adoption beyond MoQ, announcements, pre-1.0 public API cleanup
(once hot-tier verification is far enough along), and items deferred by priority
or waiting on outside parties, upstream releases, or standards. m5 holds
performance work, weekly benchmark routing, and benchmark refreshes.
