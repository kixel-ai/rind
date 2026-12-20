# Benchmark fairness and public-API parity

## Goal

Every benchmark in `rind-bench` and `rind-bench-boring` exercises each compared library through its fastest user-intended public API — direct C public APIs for OpenSSL and BoringSSL, and public Rust APIs for `aws-lc-rs`, `ring`, `RustCrypto`, `graviola`, `libcrux`, and `verified-garbage` — without deprecated or low-level shortcuts, unfair pre-binding, or missing secret-key wipes, and `docs/benchmarks.md` and `README.md` disclose C-direct versus Rust-crate baselines accurately.

Non-goals: modifying `rind` algorithms or proofs, adding new primitives, adding separate `rust-openssl` or `boring` safe-Rust-crate columns, building a native C benchmark harness outside `swole`, or running the full multi-host report refresh (handled by [bench-report-refresh](/quest/m5/bench-report-refresh.md)).

## Plan

All quests in this epic run independently in parallel; none blocks another or blocks [bench-report-refresh](/quest/m5/bench-report-refresh.md). Cross-library `swole` timing-window reporting stays in [swole-sim-cutover](/quest/m5/swole-sim-cutover.md).

## Related

- [Refresh the benchmark report before rind 0.7.0](/quest/m5/bench-report-refresh.md) - re-measures all hosts after fairness fixes land
- [Bump swole past SwoleSim cutover and PROTOCOL 2 / bench --report v4](/quest/m5/swole-sim-cutover.md) - adds automated cross-library timing-window reporting
