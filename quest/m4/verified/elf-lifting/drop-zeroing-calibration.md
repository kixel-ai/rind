# [L] Automated ELF Drop::drop zeroization proofs calibrated on four core key types

## Goal

`admin/prove` extracts the compiled release ELF bytes of `Drop::drop` for four representative secret key types (`aead::Key`, `ed25519::KeyPair`, `agreement::PrivateKey`, and `kem::DecapsulationKey`) on x86_64 and aarch64, lifts them automatically into `RindIsa`, and proves in Lean that every exit path writes zero to every byte in `[self .. self + size_of::<T>()]`. Non-goal: proving stack-temporary wiping outside `rind-fips` or covering all remaining key types before calibration.

## Plan

Decided 2026-12-07 (maintainer, `/quest-plan`): ✅ build an automated symbolic ELF-to-`RindIsa` lifter and `bv_decide` / symbolic-execution postcondition checker calibrated on four core key types (`aead::Key`, `ed25519::KeyPair`, `agreement::PrivateKey`, `kem::DecapsulationKey`) before expanding to every type in `rind/tests/zeroing.rs` (rejected: covering all key types in one XL PR; moving wipes into fixed naked `asm!` routines alone, which cannot catch a `Drop` impl that omits a field or miscomputes struct size; dropping).

- **ELF extraction and lifting:** Reuse `admin/prove-bytes` / `admin/vg-bytes` symbol extraction to pull the exact release ELF bytes (plus any direct internal wipe callees such as `low::zeroise`) and `size_of::<T>()` metadata for each target `Drop::drop` on `x86_64-unknown-linux-gnu` and `aarch64-unknown-linux-gnu`. Build a reusable ELF-to-`RindIsa` lifter under `admin/` + `proofs/verified-garbage/RindIsa/` that decodes straight-line and simple counted-loop LLVM output (including vector zero-stores such as `vmovdqu`/`stp q0, q0`) into `VG.Prog` and checks any newly modeled instructions via `admin/prove vg` cosimulation.
- **Automated zeroization tactic:** Write a symbolic-memory / `bv_decide` Lean tactic that executes every reachable control-flow path of the lifted `Drop::drop` from an arbitrary initial memory state and proves `∀ off < size_of::<T>(), post_mem (self + off) = 0`, catching both missed struct fields (including padding where `zeroise_value` wipes the full object) and LLVM dead-store elimination. Include a negative fixture test confirming that removing a wipe or leaving one byte unwiped fails the proof.
- **CI integration and docs:** Gate the four calibrated types in `admin/prove lean` (replayed by `admin/kernel-replay.lean`, `nanoda_bin`, and `con-ron`), measure check wall time and peak RSS, and update `proofs/README.md`'s TCB & Axiom Ledger ("drops are ignored") and `AUDIT.md` to record what the binary zeroization check covers.
