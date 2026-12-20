module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Aarch64.Argon2Memory
@[expose] public section

open VG VG.AArch64 Rind.AArch64.Argon2 rind.aarch64.asm
open Aeneas.Std
namespace rind.aarch64.argon2
local notation "W" => BitVec 64
local notation "Line" => Rind.Argon2.State

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def which (rows : Bool) (i : Nat) := if rows then decide (16 ≤ i) else decide (2 ≤ i % 4)
def lane (rows : Bool) (i : Nat) := if rows then i % 16 else 2 * (i / 4) + i % 2

def values (rows : Bool) (x y : Line) (i : Nat) : W :=
  (if which rows i then y else x).val[lane rows i]!.bv

def writes (m : Mem) (p : Addr) (rows : Bool) (f : Nat → W) : Nat → Mem
  | 0 => m
  | i+1 => Mem.write (writes m p rows f i) (p + BitVec.ofNat 64 (offset rows i)) 8 (f i)

def control (sha : Bool) (s : S) :=
  let g := s.vg.gpr
  (g .x0, g .x1, g .x2, g .x3, g .x4, g .x5, g .x6, g .x7,
   s.vg.sp, others s.vg, s.x29, callee sha s)

theorem split_pair (a b c d : W) : ofVDwords a b = ofVDwords c d ↔ a = c ∧ b = d := by
  unfold ofVDwords
  bv_decide

theorem store_mem (g : VG.AArch64.State) (p : Addr) (n : Nat) (v : BitVec (8*n)) :
    g.store p n v = if InRegions g.wr p n then some (setMem g (g.mem.write p n v)) else none := rfl

theorem store_spec (sha : Bool) (r : Reg)
    (s : S) (x y : Line) (h : first s = packed x) (k : second sha s = packed y)
    (hw : InRegions s.vg.wr (s.vg.gpr r) 256) :
    ∃ t, run (Rind.AArch64.Argon2.store sha r) s = some t ∧ control sha t = control sha s ∧
      first t = packed x ∧ second sha t = packed y ∧
      t.vg.mem = writes s.vg.mem (s.vg.gpr r) true (values true x y) 32 := by
  cases sha <;>
    simp only [first, second, packed, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, split_pair] at h k
  all_goals
    simp +decide (maxSteps := 1000000) (disch := decide)
      only [Rind.AArch64.Argon2.store, pairs, rider, Rind.AArch64.Argon2.lanes, List.cons_append,
      List.nil_append, ↓reduceIte, Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod,
      run_cons, run_nil, Rind.AArch64.exec, VG.AArch64.exec, Rind.AArch64.stQ,
      Size.bits, Option.map_some, Option.bind_some, read_x, BitVec.setWidth_eq,
      store_mem, gpr_setMem, v_setMem, mem_setMem, sp_setMem, others_setMem, wr_setMem,
      sub_at hw, BitVec.add_assoc, write_pair,
      Option.some.injEq, exists_eq_left', first, second, packed, control, callee, nonvolatile, h, k,
      writes, values, lane, offset, true_and]
    rfl

theorem read_apart {a b : Addr} {n : Nat}
    (hd : Region.Disjoint ⟨a,n⟩ ⟨b,n⟩)
    (m : Mem) (i j : Addr) (x : W) (hi : i.toNat + 8 ≤ n) (hj : j.toNat + 8 ≤ n) :
    (m.write (a + i) 8 x).read (b + j) 8 = m.read (b + j) 8 := by
  apply read_congr
  intro k hk
  apply write_other
  apply rind.asm.outside (base := a + i) (len := 8)
  intro ha
  apply hd (b + j + BitVec.ofNat 64 k)
  · simp only [Region.Contains] at ha ⊢
    bv_omega
  · exact rind.asm.contains_byte (a := b + j) (n := 8)
      (by simp only [Region.Contains, rind.asm.add_sub_left]; exact hj) hk

def combined (rows : Bool) (x y : Line) (m : Mem) (a : Addr) (i : Nat) :=
  values rows x y i ^^^ source m a (offset rows i)

def FeedSpec (sha rows : Bool) : Prop :=
  ∀ (s : S) (x y : Line)
    (_h : first s = packed x) (_k : second sha s = packed y)
    (_hr : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr (if rows then .x6 else .x5)) (if rows then 256 else 928))
    (_hw : InRegions s.vg.wr (s.vg.gpr (if rows then .x5 else .x0)) (if rows then 256 else 928))
    (_hd : Region.Disjoint ⟨s.vg.gpr (if rows then .x5 else .x0), if rows then 256 else 928⟩
                          ⟨s.vg.gpr (if rows then .x6 else .x5), if rows then 256 else 928⟩),
    ∃ t, run (if rows then feed sha true .x6 .x5 else emit sha) s = some t ∧ control sha t = control sha s ∧
      first t = packed x ∧ second sha t = packed y ∧
      t.vg.mem = writes s.vg.mem (s.vg.gpr (if rows then .x5 else .x0)) rows
        (combined rows x y s.vg.mem (s.vg.gpr (if rows then .x6 else .x5))) 32

local macro "verifyFeed" : tactic => `(tactic| (
  intro s x y h k hr hw hd
  simp only [first, second, packed, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, split_pair] at h k hr hw hd ⊢
  simp +decide (maxSteps := 1000000) (disch := decide)
      only [Rind.AArch64.Argon2.feed, emit, pairs, rider, Rind.AArch64.Argon2.lanes, v, List.cons_append,
      List.nil_append, ↓reduceIte, Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, Nat.reduceDiv,
      run_cons, run_nil, Rind.AArch64.exec, VG.AArch64.exec, Rind.AArch64.stQ, Rind.AArch64.ldQ,
      Size.bits, Size.bytes, addr, VOp.eval, Option.map_some, Option.bind_some, read_x, BitVec.setWidth_eq,
      store_mem, gpr_setMem, v_setMem, mem_setMem, sp_setMem, others_setMem, wr_setMem,
      sub_at hw, BitVec.add_assoc, write_pair,
      gpr_write, gpr_setV, v_setV, v_write, VG.AArch64.State.load, rd_setV, wr_setV, rd_write,
      wr_write, rd_setMem, others_setV, others_write, sub_at hr, read_pair, wide_xor, read_apart hd, sp_setV, sp_write, mem_setV, mem_write,
      Option.some.injEq, exists_eq_left', control, callee, nonvolatile, h, k,
      writes, combined, values, lane, offset, source, true_and]
  rfl))

private theorem neonRows : FeedSpec false true := by verifyFeed
private theorem neonCols : FeedSpec false false := by verifyFeed
private theorem shaRows : FeedSpec true true := by verifyFeed
private theorem shaCols : FeedSpec true false := by verifyFeed

theorem feed_spec : ∀ sha rows, FeedSpec sha rows
  | false, true => neonRows
  | false, false => neonCols
  | true, true => shaRows
  | true, false => shaCols

end rind.aarch64.argon2
