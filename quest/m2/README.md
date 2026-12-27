# m2: remaining hot-tier proofs and TCB hardening

## Goal

Finish proving every remaining hot-tier operation on x86_64 and aarch64
([verified](/quest/m2/verified/README.md)), finish Rust panic-freedom and
spec-grounding TCB hardening ([tcb](/quest/m2/tcb/README.md)), and publish
[the correctness announcement](/quest/m2/correctness-announcement.md) once
signed `✓` audit pages, Rust panic-freedom coverage, local upstream HOL Light
replays, and green scheduled replays are in place.

## Plan

Holds non-PQ/non-TLS hot-tier verification (`axiom-generation`),
TCB hardening (`panic-freedom` supporting `✓`'s Rust panic-freedom guarantee,
and `spec-grounding`), and the correctness announcement.
Rescoped 2026-12-22 (maintainer, `/quest-plan` verification-first backlog audit): moved `coverage-gate-blame`, `aeneas-fn-pointers`, and `drop-glue-sail-kraken` (retargeted from `RindIsa`) to [m4](/quest/m4/README.md). OSS-Fuzz integration ([google/oss-fuzz#16607](https://github.com/google/oss-fuzz/pull/16607)) is tracked directly in [docs/audit/overview.md](/docs/audit/overview.md).
Adoption, CI/release automation, external waits, and
performance work sit in later milestones so formal verification stays first.
Amended 2026-12-27 (maintainer, `/quest-plan` first-principles audit): ✅ gate [verified](/quest/m2/verified/README.md) post-foundation proof expansion behind [maintainer-review-current-checkmarks](/quest/m1/foundations/maintainer-review-current-checkmarks.md) so the maintainer signs the first batch and measures review cost before further proof expansion, and move [ML-DSA spec grounding](/quest/m2/tcb/spec-grounding/ml-dsa.md) into `m2/tcb/spec-grounding/` when retiring `m3` cold-tier proofs.
