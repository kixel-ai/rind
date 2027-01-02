# m2: remaining hot-tier proofs and TCB hardening

## Goal

Finish proving every remaining hot-tier operation on x86_64 and aarch64
([verified](/quest/m2/verified/README.md)), prove the single pure-Rust
`portable` backend (64-bit limbs) in sibling epic
([portable](/quest/m2/portable/README.md)), finish deeper TCB hardening—Rust
panic freedom, spec grounding, Windows PE/COFF emitted-bytes verification,
continuous BINSEC lift cosimulation, and folding constant-time proofs into
end-to-end `✓` ([tcb](/quest/m2/tcb/README.md))—and publish
[the correctness announcement](/quest/m2/correctness-announcement.md)
once allowlisted verbatim-axiom & linked-footnote `✓` audit pages, Rust
panic-freedom coverage, and green scheduled replays are in place.

## Plan

Holds non-PQ/non-TLS hot-tier verification (`axiom-generation`),
TCB hardening (`panic-freedom` supporting `✓`'s Rust panic-freedom guarantee,
and `spec-grounding`), and the correctness announcement.
Rescoped 2026-12-22 (maintainer, `/quest-plan` verification-first backlog audit): moved `coverage-gate-blame`, `aeneas-fn-pointers`, and `drop-glue-sail-kraken` (retargeted from `RindIsa`) to [m4](/quest/m4/README.md). OSS-Fuzz integration ([google/oss-fuzz#16607](https://github.com/google/oss-fuzz/pull/16607)) is tracked directly in [docs/audit/overview.md](/docs/audit/overview.md).
Adoption, CI/release automation, external waits, and
performance work sit in later milestones so formal verification stays first.
Amended 2026-12-27 (maintainer, `/quest-plan` first-principles audit): ✅ gate [verified](/quest/m2/verified/README.md) post-foundation proof expansion behind signing the first live-`✓` foundation batch (completed in [#3194](https://github.com/kixel-ai/rind/pull/3194), unblocking `m2/verified/` on 2026-12-29), and move [ML-DSA spec grounding](/quest/m2/tcb/spec-grounding/ml-dsa.md) into `m2/tcb/spec-grounding/` when retiring `m3` cold-tier proofs.
