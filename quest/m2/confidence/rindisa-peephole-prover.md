# [M] Reusable RindIsa basic-block peephole equivalence prover calibrated on P-521 shrd

## Goal

`proofs/verified-garbage/RindIsa/` provides a reusable basic-block peephole equivalence prover that proves semantic and leakage-trace bisimulation between an original `RindIsa` program and a locally rewritten `RindIsa` program, calibrated end to end on one x86_64 P-521 routine (`bignum_mul_p521` with `shrd r64, r64, imm8` rewritten to `shr`/`shl`/`or`), including the explicit contract transfer from s2n-bignum's HOL Light theorem to the original `RindIsa` `VG.Exec` execution while `admin/prove lean` checks the original bytes against HOL Light and the emitted bytes against the rewritten Lean `Prog`. Non-goal: general-purpose compiler verification or rewriting non-local control flow.

## Plan

Decided 2026-12-11 (maintainer, /quest-run): ✅ generalize AvxIfma's kernel-checked computable checker (`chkCode`/`chkBlock`) with automatic backward register and flag liveness and a table of local rewrite rules proved once. Discharge each routine with kernel `decide`. Prove the parametric `shrd d, s, n` ↔ `mov tmp, s; shl tmp, (64-n); shr d, n; or d, tmp` rule with only Lean's three standard axioms. Other rules may opt into `bv_decide`. This supersedes the 2026-12-07 /quest-plan choice (rejected: per-window bv_decide with manual dead-register/flag annotations).

- **Generalize AvxIfma bisimulation:** Compose local equivalences into a whole-routine `Bisim` for straight-line blocks. Bind both sides in `admin/prove lean` since the HOL Light shell for `admin/prove bytes` lacks Lean. Keep the upstream proof for the later port in `m3/verified/hol-light-to-lean.md`.
- **HOL Light-to-`RindIsa` contract transfer:** Byte equality identifies the original instruction stream and `Bisim` relates two `RindIsa` `VG.Exec` runs, but connecting s2n-bignum's HOL Light postcondition to `VG.Exec` under the upstream ABI and memory preconditions requires an explicit contract-transfer step. As part of calibration on `bignum_mul_p521`, state the exact correspondence between HOL Light's x86 state/postcondition and `RindIsa`'s `VG.Exec` contract (proving the wrapper-level state/ABI bridge in Lean and recording the cross-ISA-model correspondence between s2n-bignum's HOL Light x86 semantics and `RindIsa`'s cosimulated x86_64 semantics as an explicit pinned assumption in `proofs/README.md`'s TCB & Axiom Ledger and `Axioms.lean`).
- **Mechanical rewriter and byte binding:** Add a deterministic rewriter step (in `admin/parse-asm` or a small helper under `admin/`) that transforms `shrd dst, src, imm8` into the `shr`/`shl`/`or` sequence proven in [kixel-ai/rind#1507](https://github.com/kixel-ai/rind/pull/1507), and emits both the original and rewritten `RindIsa` `Prog`s. Extend `admin/prove bytes` / `admin/prove lean` so CI checks: (1) the original `Prog` assembles to the exact bytes s2n-bignum's HOL Light theorem is about, (2) Lean proves `Bisim original rewritten` (functional output and constant-time leakage trace identical), and (3) rind's release build emits the rewritten `Prog`'s exact bytes.
- **Calibration checks:** Measure Lean check time, kernel replay (`admin/kernel-replay.lean`, `nanoda_bin`, `con-ron`), and cosimulation (`admin/prove vg`) on `bignum_mul_p521` before scaling to the remaining 12 P-521 files.

## Related

- [x86_64 P-521 replaces microcoded shrd via RindIsa peephole proofs](/quest/m5/speed/p521-shrd-free.md) - applies this prover across all 13 P-521 routines to close the desktop E-core gap
- [rind's HOL Light proofs are ported to Lean](/quest/m3/verified/hol-light-to-lean.md) - long-term unification of upstream HOL Light proofs with `RindIsa`
