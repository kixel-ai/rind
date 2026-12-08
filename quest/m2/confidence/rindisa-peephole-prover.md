# [M] Reusable RindIsa basic-block peephole equivalence prover calibrated on P-521 shrd

## Goal

`proofs/verified-garbage/RindIsa/` provides a reusable basic-block peephole equivalence prover (via `bv_decide`) that proves semantic and leakage-trace bisimulation between an original `RindIsa` program and a locally rewritten `RindIsa` program, calibrated end to end on one x86_64 P-521 routine (`bignum_mul_p521` with `shrd r64, r64, imm8` rewritten to `shr`/`shl`/`or`) while `admin/prove bytes` checks the original bytes against HOL Light and the emitted bytes against the rewritten Lean `Prog`. Non-goal: general-purpose compiler verification or rewriting non-local control flow.

## Plan

Decided 2026-12-07 (maintainer, `/quest-plan`): ✅ build a reusable Lean `RindIsa` peephole equivalence prover using `bv_decide` (generalizing `proofs/verified-garbage/AvxIfma/`'s EVEX-to-VEX bisimulation) and calibrate it on `bignum_mul_p521` before applying it across all 13 P-521 files (rejected: proving the `shrd`-free rewrite directly in HOL Light, which creates no reusable Lean tool and adds HOL Light to port under `m5/verified/hol-light-to-lean.md`; dropping).

- **Generalize `AvxIfma` bisimulation:** Inspect `proofs/verified-garbage/AvxIfma/` and `proofs/verified-garbage/RindIsa/X86_64.lean` (which already models `.shrd`). Build a reusable Lean library/tactic that splits two straight-line or identically structured `VG.Prog` blocks into matched windows, discharges per-window register, flag, memory, and leakage-trace equivalence via `bv_decide` (given explicit dead-register / dead-flag annotations where a peephole uses a scratch register or alters dead flags), and composes window equivalences into a whole-routine `Bisim` theorem.
- **Mechanical rewriter and byte binding:** Add a deterministic rewriter step (in `admin/parse-asm` or a small helper under `admin/`) that transforms `shrd dst, src, imm8` into the `shr`/`shl`/`or` sequence proven in [kixel-ai/rind#1507](https://github.com/kixel-ai/rind/pull/1507), and emits both the original and rewritten `RindIsa` `Prog`s. Extend `admin/prove bytes` / `admin/prove lean` so CI checks: (1) the original `Prog` assembles to the exact bytes s2n-bignum's HOL Light theorem is about, (2) Lean proves `Bisim original rewritten` (functional output and constant-time leakage trace identical), and (3) rind's release build emits the rewritten `Prog`'s exact bytes.
- **Calibration target:** Prove and wire `bignum_mul_p521` first, measuring Lean check time, kernel replay (`admin/kernel-replay.lean`, `nanoda_bin`, `con-ron`), and cosimulation (`admin/prove vg`), and documenting the HOL-to-Lean bisimulation composition explicitly in `proofs/README.md`'s TCB & Axiom Ledger.

## Related

- [x86_64 P-521 replaces microcoded shrd via RindIsa peephole proofs](/quest/m2/speed/p521-shrd-free.md) - applies this prover across all 13 P-521 routines to close the desktop E-core gap
- [rind's HOL Light proofs are ported to Lean](/quest/m5/verified/hol-light-to-lean.md) - long-term unification of upstream HOL Light proofs with `RindIsa`
