# Benchmark fairness, BoringSSL coverage, and harness guardrails

## Goal

Make `rind`'s benchmark suite, published reports, and `swole` integration structurally fair and transparent across every compared library—including BoringSSL—so every published speedup reflects real algorithmic performance rather than harness, FFI-setup, or reporting artifacts.

## Plan

Non-goals: changing `rind`'s algorithms or proofs, re-litigating the 6 benchmark hosts or core-reservation mechanism ([bench](/quest/m5/bench/README.md)), or duplicating [swole-sim-cutover](/quest/m5/swole-sim-cutover.md), [azure-bench-workflow](/quest/m5/bench/azure-bench-workflow.md), or [load-aware-benchmarking](/quest/m5/bench/load-aware-benchmarking.md).

Upstream harness work lives in `kixel-ai/swole` rather than here:

- [kixel-ai/swole#382](https://github.com/kixel-ai/swole/issues/382) — surface and guard against silent `Kept` timing-window flips when a benchmark returns a `Drop` type.
- [kixel-ai/swole#383](https://github.com/kixel-ai/swole/issues/383) — support batched input preparation so in-place mutating benchmarks (like AEAD `open`) avoid per-call clock overhead.

## Related

- [bench](/quest/m5/bench/README.md) - weekly bench gating and shared-host collection rules
- [bench-report-refresh](/quest/m5/bench-report-refresh.md) - regenerates `docs/benchmarks.md` and `README.md` before `rind` 0.7.0 (picks up whichever fairness quests have landed; not blocked by this epic)
