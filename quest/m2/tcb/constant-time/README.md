# Fold constant-time proofs into the end-to-end Lean guarantee

## Goal

Eliminate the permanent split between functional-correctness `✓` (`benchmarks/verified/`) and empirical/unaudited constant-time status (`benchmarks/constant-time.toml`, where only `aarch64` `sha3-*` is `proven` today, most x86_64 TLS 1.3 primitives are `tested` while ChaCha20-Poly1305 and ML-KEM sit at `unaudited`, and all Lean CT proofs sit at `unaudited`), fulfilling `VISION.md` North Star #1: *"Fold constant-time proofs directly into the end-to-end guarantee rather than leaving them side-by-side forever."*

Non-goals: dropping empirical/symbolic CT checks (`admin/ct-binsec`, `admin/ctgrind`, `admin/ct-vartime`, `admin/ct-sde`, `admin/ct-qemu`) before both assembly leakage models and Rust/LLVM boundary coverage are audited, or weakening functional-correctness `✓` gates.

## Plan

Decided 2027-01-01 (maintainer, `/quest-plan` vision backlog audit): ✅ plan a two-stage epic in `m2/tcb/constant-time/` to (1) ground the leakage observers (`X86_OBSERVER` and AArch64 Sail leakage) and close `tested` → `proven` assembly CT gaps across hot-tier primitives, then (2) fold CT directly into end-to-end `✓` classification and red-team mutation tests.

- Stage 1: [ground-leakage-observers-and-close-tested-gaps](/quest/m2/tcb/constant-time/ground-leakage-observers-and-close-tested-gaps.md) (`[M]`)
- Stage 2: [fold-ct-into-top-level-theorems](/quest/m2/tcb/constant-time/fold-ct-into-top-level-theorems.md) (`[M]`)
