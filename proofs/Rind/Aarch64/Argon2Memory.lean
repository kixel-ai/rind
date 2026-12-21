module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Aarch64.Argon2Rounds
public import Rind.Argon2.Lines
@[expose] public section

open VG VG.AArch64 Rind.AArch64.Argon2 rind.aarch64.asm
open Aeneas.Std
namespace rind.aarch64.argon2
local notation "W" => BitVec 64
local notation "Line" => Rind.Argon2.State

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

theorem read_pair (m : Mem) (a : Addr) :
    m.read a 16 = ofVDwords (m.read a 8) (m.read (a + 8) 8) := by
  simp only [Mem.read, BitVec.add_assoc, BitVec.reduceAdd, ofVDwords]
  bv_decide

theorem write_pair (m : Mem) (a : Addr) (x y : W) :
    m.write a 16 (ofVDwords x y) = (m.write a 8 x).write (a + 8) 8 y := by
  funext b
  simp only [Mem.write, show b - (a + 8) = b - a - 8 by bv_omega]
  generalize b - a = d
  by_cases h : d.toNat < 16
  · have hh : d = BitVec.ofNat 64 d.toNat := by simp
    generalize d.toNat = i at *
    subst d
    interval_cases i <;> simp [ofVDwords] <;> bv_decide
  · rw [ite_eq_right h, ite_eq_right (by bv_omega), ite_eq_right (by omega)]

def offset (rows : Bool) (i : Nat) := if rows then 8 * i else 128 * (i / 4) + 8 * (i % 4)
def index (rows : Bool) (right : Bool) (j : Nat) :=
  if rows then (if right then 16 else 0) + j
  else 4 * (j / 2) + (if right then 2 else 0) + j % 2

def slice (rows : Bool) (f : Nat → W) (right : Bool) : Line :=
  Array.make 16#usize (List.ofFn fun j : Fin 16 => ⟨f (offset rows (index rows right j.val))⟩)

theorem slice_word (rows : Bool) (f : Nat → W) (right : Bool) (j : Nat) (hj : j < 16) :
    (slice rows f right).val[j]!.bv = f (offset rows (index rows right j)) := by
  rw [slice, Array.make_val, getElem!_pos _ _ (by simp; omega), List.getElem_ofFn]

def source (m : Mem) (p : Addr) (i : Nat) : W := m.read (p + BitVec.ofNat 64 i) 8

def input (s : S) (i : Nat) : W :=
  source s.vg.mem (s.vg.gpr .x1) i ^^^ source s.vg.mem (s.vg.gpr .x2) i

theorem wide_xor (a b c d : W) :
    ofVDwords a b ^^^ ofVDwords c d = ofVDwords (a ^^^ c) (b ^^^ d) := BitVec.xor_append

theorem sub_at {rs : List Region} {a : Addr} {n : Nat} (h : InRegions rs a n)
    (k : Addr) (m : Nat) (hk : k.toNat + m ≤ n) : InRegions rs (a + k) m := by
  simpa using InRegions.sub h k.toNat m hk

theorem input_spec (sha : Bool) (s : S)
    (hx : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x1) 256)
    (hy : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x2) 256) :
    ∃ t, run (read sha) s = some t ∧ saved sha t = saved sha s ∧
      first t = packed (slice true (input s) false) ∧ second sha t = packed (slice true (input s) true) := by
  cases sha <;>
    simp +decide (maxSteps := 1000000) (disch := decide)
      only [Rind.AArch64.Argon2.read, pairs, rider, Rind.AArch64.Argon2.lanes, v, List.cons_append, List.nil_append,
      ↓reduceIte, Nat.reduceAdd, Nat.reduceMul,
      run_cons, run_nil, Rind.AArch64.exec, VG.AArch64.exec, VOp.eval, Rind.AArch64.ldQ,
      Size.bits, Option.map_some, Option.bind_some, read_x, gpr_write, BitVec.setWidth_eq,
      gpr_setV, v_setV, v_write, VG.AArch64.State.load, rd_setV, wr_setV, rd_write, wr_write, sub_at hx, sub_at hy,
      BitVec.add_assoc, read_pair, wide_xor,
      Option.some.injEq, exists_eq_left', first, second, packed, saved, callee, nonvolatile,
      sp_setV, sp_write, mem_setV, mem_write, others_setV, others_write, true_and,
      slice_word, input, source, offset, index] <;> constructor <;> rfl

theorem gather_spec (sha : Bool) (s : S)
    (hx : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x4) 928) :
    ∃ t, run (gather sha) s = some t ∧ saved sha t = saved sha s ∧
      first t = packed (slice false (source s.vg.mem (s.vg.gpr .x4)) false) ∧ second sha t = packed (slice false (source s.vg.mem (s.vg.gpr .x4)) true) := by
  cases sha <;>
    simp +decide (maxSteps := 1000000) (disch := decide)
      only [gather, pairs, Rind.AArch64.Argon2.lanes, List.cons_append, List.nil_append,
      ↓reduceIte, Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod,
      run_cons, run_nil, Rind.AArch64.exec, VG.AArch64.exec, Rind.AArch64.ldQ,
      Size.bits, Option.map_some, Option.bind_some, gpr_write, BitVec.setWidth_eq,
      gpr_setV, v_setV, v_write, VG.AArch64.State.load, rd_setV, wr_setV, rd_write, wr_write, sub_at hx, addr, Size.bytes,
      BitVec.add_assoc, read_pair,
      Option.some.injEq, exists_eq_left', first, second, packed, saved, callee, nonvolatile,
      sp_setV, sp_write, mem_setV, mem_write, others_setV, others_write, true_and,
      slice_word, source, offset, index, Nat.reduceDiv] <;> constructor <;> first | rfl | trivial

end rind.aarch64.argon2
