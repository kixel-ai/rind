module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Aarch64.Argon2Grid
@[expose] public section

open VG VG.AArch64 Rind.AArch64.Argon2 rind.aarch64.asm
open Aeneas.Std Rind.Argon2 rind.argon2 rind.argon2.low.generic.argon2
namespace rind.aarch64.argon2

def Runs (p : Prog I) (s t : S) := ∃ trace, Exec I p s trace t

theorem Runs.seq {a b : Prog I} {s u t : S} (ha : Runs a s u) (hb : Runs b u t) :
    Runs (.seq a b) s t := by
  obtain ⟨_, h⟩ := ha
  obtain ⟨_, k⟩ := hb
  exact ⟨_, .seq h k⟩

theorem block {a : List Ins} {s t : S} (h : run a s = some t) : Runs (.block a) s t := by
  obtain ⟨⟨_, _⟩, hx, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨_, .block hx⟩

theorem chain {a b : List Ins} {s u t : S} (ha : run a s = some u) (hb : run b u = some t) :
    run (a ++ b) s = some t := by
  obtain ⟨⟨_, _⟩, h, rfl⟩ := Option.map_eq_some_iff.mp ha
  obtain ⟨⟨_, _⟩, k, rfl⟩ := Option.map_eq_some_iff.mp hb
  unfold run
  rw [execBlock_append_of h k]; rfl

theorem four {body : Prog I} (Inv : Nat → S → Prop)
    (next : ∀ n < 4, ∀ s, Inv n s → ∃ t, Runs body s t ∧ Inv (n+1) t ∧
      I.eval (.flags .ne) t = some (decide (n+1 < 4)))
    {s : S} (h : Inv 0 s) : ∃ t, Runs (.loop body (.flags .ne)) s t ∧ Inv 4 t := by
  obtain ⟨a, ⟨_, ha⟩, ia, za⟩ := next 0 (by decide) s h
  obtain ⟨b, ⟨_, hb⟩, ib, zb⟩ := next 1 (by decide) a ia
  obtain ⟨c, ⟨_, hc⟩, ic, zc⟩ := next 2 (by decide) b ib
  obtain ⟨d, ⟨_, hd⟩, id, zd⟩ := next 3 (by decide) c ic
  exact ⟨d, ⟨_, .loopNext ha za (.loopNext hb zb (.loopNext hc zc (.loopExit hd zd)))⟩, id⟩

structure Params where
  dst : Addr
  left : Addr
  right : Addr
  buf : Addr
  feed : Addr
  mode : Addr
  info : Bool × List Region × List Region × (Nat → BitVec 64) × (String → Addr)
  fp : Addr
  kept : Callee

def cursor (p : Params) (rows : Bool) (n : Nat) :=
  (if rows then p.dst else ptr p.dst false n,
   ptr p.left true (if rows then n else 4), ptr p.right true (if rows then n else 4), p.mode,
   ptr p.buf rows n, ptr p.feed rows n, ptr p.dst true (if rows then n else 4),
   BitVec.ofNat 64 (4-n), p.buf, p.info, p.fp, p.kept)

def bump (rows : Bool) : List Ins :=
  if rows then [advance .x1 256, advance .x2 256, advance .x4 256, advance .x5 256, advance .x6 256, .subsImm .x7 .x7 1]
  else [advance .x4 32, advance .x5 32, advance .x0 32, .subsImm .x7 .x7 1]


private theorem zero_flag (g : VG.AArch64.State) (a b : Addr) :
    (g.addWithCarry .x .x7 a b true).zf = decide (adcV a b true = 0) := rfl

theorem tick (sha : Bool) (p : Params) (rows : Bool) (n : Nat) (hn : n < 4) (s : S)
    (h : control sha s = cursor p rows n) :
    ∃ t, run (bump rows) s = some t ∧ control sha t = cursor p rows (n+1) ∧ t.vg.mem = s.vg.mem ∧
      I.eval (.flags .ne) t = some (decide (n+1 < 4)) := by
  have count : adcV (BitVec.ofNat 64 (4-n)) (~~~1#64) true = BitVec.ofNat 64 (4-(n+1)) := by
    interval_cases n <;> decide
  have keep : callee sha s = p.kept := by
    simp only [control, cursor, Prod.mk.injEq] at h
    exact h.2.2.2.2.2.2.2.2.2.2.2
  cases rows <;> simp only [control, cursor, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte] at h
  all_goals simp only [cursor, ← keep]
  all_goals
    simp +decide only [bump, advance, run_cons, run_nil, Rind.AArch64.exec, VG.AArch64.exec,
      Option.map_some, Option.bind_some, ↓reduceIte, Size.bits, read_x, gpr_write, gpr_addWithCarry,
      mem_write, mem_addWithCarry, sp_write, sp_addWithCarry, others_write, others_addWithCarry,
      Option.some.injEq, exists_eq_left', control, callee, nonvolatile, v_addWithCarry, v_write, h, count, true_and]
    constructor
    · simp only [ptr, step, Bool.false_eq_true, ↓reduceIte, add_ofNat, Nat.mul_add, Nat.mul_one]
    · simp only [CondCode.holds, zero_flag, count]
      interval_cases n <;> decide

end rind.aarch64.argon2
