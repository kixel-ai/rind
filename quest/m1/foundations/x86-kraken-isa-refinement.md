# [L] Ground Lean's x86_64 ISA semantics against AeneasVerif/kraken

## Goal

Adopt [`AeneasVerif/kraken`](https://github.com/AeneasVerif/kraken) (the MIT-licensed Lean 4 x64 and AArch64 assembly semantics framework maintained by the Lean FRO, Google, and INRIA, validated against Intel SDE and Intel's machine-readable SDM) as Rind's audited x86_64 Lean ISA foundation, prove in Lean that VG and `RindIsa`'s x86_64 instructions refine Kraken's semantics (using upstream `s2n-bignum`'s `x86.ml` only for concrete-byte encoding checks or instructions Kraken lacks), and quarantine any remaining ungrounded AVX-512, IFMA, and VAES extensions with layered validation.

## Plan

Decided 2026-12-16 (maintainer, `/quest-plan`): ✅ adopt `AeneasVerif/kraken` as Rind's x86_64 Lean ISA foundation (instead of rolling our own x86_64 ISA repo or manually transliterating all of `s2n-bignum`'s `x86.ml`), gate x86_64 `hol-light-to-lean` porting on grounding against it, keep AArch64-on-Sail (`ArmPilot`) moving, and run the Level 2 HOL-Light-to-Lean kernel replay spike in parallel (rejected: building a standalone Rind x86_64 ISA repo; porting x86_64 HOL Light proofs onto ungrounded VG models; dropping x86_64 HOL Light porting indefinitely).

- Pin `AeneasVerif/kraken` in `proofs/lakefile.toml` (coordinating the Lean toolchain bump from `v4.36.0` to `v4.37.0` or the revision matching Aeneas).
- Bridge Rind's byte-level `VG.X86_64` / `RindIsa.X86_64` instruction decoders to Kraken's x64 assembly AST (`Kraken.X64.Syntax`, `Semantics`, `SIMD`, `Sha256`, `SysV`), keeping Rind's emitted-byte checks (`admin/prove vg` / `admin/apple-bytes`) to tie concrete machine code to the Kraken AST.
- Prove instruction-level refinement in Lean for every VG and `RindIsa` x86_64 instruction Kraken covers (64-bit/partial-register GPRs, flags, BMI/BMI2/ADX, SIMD/AVX2, SHA-256), discharging VG's x86_64 model out of the TCB for those routines.
- For instructions Kraken does not yet cover (e.g., AVX-512, IFMA, VAES, VPCLMULQDQ, EVEX opmasks), either ground overlapping instructions against upstream `s2n-bignum`'s `x86.ml`, contribute/track them upstream in Kraken, or quarantine the remaining delta under `proofs/Foundations/Isa/` with adversarial edge-case hardware/SDE cosimulation.

## Related

- [Check x86_64 flag definedness against upstream HOL Light](/quest/m2/tcb/x86-flag-definedness.md) - checks flag definedness dynamically against upstream `s2n-bignum`
- [Throwaway spike: replay HOL Light proofs inside Lean's kernel](/quest/m1/foundations/hol-light-kernel-replay-spike.md) - explores replaying upstream `s2n-bignum` HOL Light proofs directly in Lean's kernel
- [rind's x86_64 and aarch64 HOL Light proofs are ported to Lean](/quest/m3/verified/hol-light-to-lean/README.md) - x86_64 ports wait on this grounding so they never move off an audited foundation
