# [L] Post-LLVM binary constant-time and translation validation calibrated on critical Rust

## Goal

`admin/prove` lifts the `rustc`-emitted release ELF bytes of four `#[inline(never)]`, loop-bounded, security-critical pure-Rust functions (`mid::p256::FixedPoint::select`, `low::portable::ct_compare`, `low::generic::mlkem_poly` compression, and `low::generic::aes_nohw` S-box) into `RindIsa` on x86_64 and aarch64, proving both VG-style binary constant-time (`ConstantTime`) and functional refinement against their Aeneas Lean specifications, eliminating `rustc`, LLVM, Charon, and Aeneas from the TCB on those functions. Non-goal: a Charon source-level taint pass or lifting all of `mid`/`high`.

## Plan

Decided 2026-12-07 (maintainer, `/quest-plan`): ✅ calibrate both binary `ConstantTime` and functional translation validation together on 3 to 4 small `#[inline(never)]` pure-Rust functions reusing the `Drop::drop` ELF-to-`RindIsa` lifter, respecting the 2026-11-18 decision in `/quest/m4/verified/README.md` rejecting a Charon source-level taint pass (rejected: binary CT only first while deferring functional refinement; a Charon taint pass; dropping).

- **Reuse the ELF-to-`RindIsa` lifter:** Extend the automated lifter from `/quest/m4/verified/elf-lifting/drop-zeroing-calibration.md` to decode the compiled release ELF bodies of the four target `#[inline(never)]` Rust functions (keeping them small and loop-bounded so LLVM codegen stays within `RindIsa`'s structured `ite`/`loop` fragment).
- **Binary constant-time + functional refinement:** For each lifted `Prog`:
  1. Prove VG-style `ConstantTime` (branch and memory-address traces depend only on public pointers/lengths, ruling out LLVM `cmov`-to-branch miscompilations that `ctgrind`/`ct-binsec` can miss under AVX-512/crypto extensions or unconstrained public inputs).
  2. Prove functional refinement via symbolic execution + `bv_decide` directly against the corresponding Aeneas/Lean specification (closing the `rustc + LLVM + Charon + Aeneas` TCB gap on those functions).
- **Maintenance calibration:** Record check wall time, peak RSS, and proof resilience under a toolchain bump or optimization-level perturbation in the PR summary so the team can decide which additional `low::generic` / `low::portable` / `mid` functions earn expansion next. Update `proofs/README.md` and `AUDIT.md` accordingly.

## Required

- [Automated ELF Drop::drop zeroization proofs calibrated on four core key types](/quest/m4/verified/elf-lifting/drop-zeroing-calibration.md) - builds and calibrates the shared ELF-to-`RindIsa` lifter
