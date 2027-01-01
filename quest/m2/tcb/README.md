# Deeper TCB hardening: panic freedom, spec grounding, PE/COFF bytes, BINSEC cosim, and end-to-end CT

## Goal

Finish machine-checking hostile-input Rust panic-freedom across public parsers and translated clippy panic-expects ([panic-freedom](/quest/m2/tcb/panic-freedom/README.md)), prove Rind-authored specs equal to publicly maintained upstream specs ([spec-grounding](/quest/m2/tcb/spec-grounding/README.md)), extend emitted-bytes verification to Windows PE/COFF ([windows-pe-bytes](/quest/m2/tcb/windows-pe-bytes.md)), continuously cosimulate BINSEC lifts in CI ([ci-binsec-lift-vs-cpu](/quest/m2/tcb/ci-binsec-lift-vs-cpu.md)), and fold constant-time proofs directly into the end-to-end `✓` guarantee ([constant-time](/quest/m2/tcb/constant-time/README.md)), continuing from [m1/foundations](/quest/m1/foundations/README.md).

## Plan

Split out of [verified](/quest/m2/verified/README.md) on 2026-12-10 (maintainer, `/quest-plan` backlog audit): ✅ keep deeper TCB hardening in its own sibling epic (originally `m4/tcb`, moved to `m2/tcb` on 2026-12-11) so [correctness-announcement](/quest/m2/correctness-announcement.md) gates on hot-tier proof completeness and public hostile-input panic-freedom ([parsers-and-entries](/quest/m2/tcb/panic-freedom/parsers-and-entries.md)) rather than multi-`[XL]` TCB research or external upstream waits (rejected: keeping all TCB epics inside `verified/`). Drop-glue binary verification was retargeted off unaudited `RindIsa` onto `ArmPilot` and Kraken and moved to `m4` on 2026-12-22, and is [done](/proofs/docs/release-rust.md#drops-proven-from-machine-code). The AArch64 proofs remain unaudited until [the three conditions](/proofs/docs/aarch64-sail.md#the-aarch64-sail-pilot) hold.
