module
public import Rind.Aarch64.Asm
public import RindIsa.AArch64.MlDsa
public import Rind.S2nMlDsa
public import VerifiedGarbage.Proof.Framework.Mem
@[expose] public section

open VG VG.AArch64 Rind.AArch64.MlDsa
open Rind.AArch64 (SMulLong)
open rind.aarch64.asm rind.spec.s2n.mldsa

namespace rind.aarch64.acc

abbrev vs : List VReg := [.v0, .v1, .v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23,
  .v24, .v25, .v26, .v27, .v28, .v29, .v30, .v31]
abbrev gs : List Reg := [.x0, .x1, .x2, .x3]

def Runs (code : List Ins) (s u : S) : Prop := ∃ t, execBlock I code s = some (u, t)

theorem Runs.append {a b : List Ins} {s u v : S} (ha : Runs a s u) (hb : Runs b u v) :
    Runs (a ++ b) s v := by
  obtain ⟨_, ha⟩ := ha
  obtain ⟨_, hb⟩ := hb
  exact ⟨_, execBlock_append_of ha hb⟩

theorem run {code : List Ins} {s u : S} {t : List Leak} {P : S → Prop}
    (e : execBlock I code s = some (u, t)) (post : P u) : ∃ u, Runs code s u ∧ P u :=
  ⟨_, ⟨_, e⟩, post⟩

def splat (x : BitVec 32) := ofVWords x x x x

theorem init (s : S) : ∃ u, Runs setup s u ∧ Frame s u vs gs ∧ u.vg.mem = s.vg.mem ∧
    u.vg.gpr .x0 = s.vg.gpr .x0 ∧ u.vg.gpr .x1 = s.vg.gpr .x1 ∧ u.vg.gpr .x2 = s.vg.gpr .x2 ∧
    u.vg.gpr .x3 = 64 ∧ u.vg.v .v0 = splat 8380417 ∧ u.vg.v .v1 = splat 58728449 := by
  unfold setup
  apply run
  · rw [execBlock_acc]
    a64_run [State.read, BitVec.setWidth_eq]
    rfl
  · unfold vs gs
    a64_out

/-- Each of the four vectors has two 64-bit accumulator registers. -/
def lo : Nat → VReg | 0 => .v24 | 1 => .v26 | 2 => .v28 | _ => .v30
def hi : Nat → VReg | 0 => .v25 | 1 => .v27 | 2 => .v29 | _ => .v31
def dst : Nat → VReg | 0 => .v16 | 1 => .v17 | 2 => .v18 | _ => .v19

def wide (a b : BitVec 128) (j : Nat) := if j < 2 then vdword a j else vdword b (j - 2)
def lane (s : S) (k j : Nat) := wide (s.vg.v (lo k)) (s.vg.v (hi k)) j

theorem product_lane (op : SMulLong) (a b x y : BitVec 128) (j : Nat) (hj : j < 4) :
    wide (op.eval false a x y) (op.eval true b x y) j =
      let p := (vword x j).signExtend 64 * (vword y j).signExtend 64
      match op with
      | .smull => p
      | .smlal => wide a b j + p
      | .smlsl => wide a b j - p := by
  have get (x y : BitVec 64) :
      vdword (ofVDwords x y) 0 = x ∧ vdword (ofVDwords x y) 1 = y := by
    unfold vdword ofVDwords
    bv_decide
  cases op <;> interval_cases j <;> simp [wide, SMulLong.eval, get]

def vec (s : S) (r : Reg) (off k : Nat) := s.vg.mem.read (s.vg.gpr r + BitVec.ofNat 64 (off + 16*k)) 16

def Readable (s : S) (r : Reg) (off : Nat) := ∀ k < 4,
  InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr r + BitVec.ofNat 64 (off + 16*k)) 16

def Products (op : SMulLong) (s u : S) (off : Nat) : Prop := ∀ k < 4,
  u.vg.v (lo k) = op.eval false (s.vg.v (lo k)) (vec s .x1 off k) (vec s .x2 off k) ∧
  u.vg.v (hi k) = op.eval true (s.vg.v (hi k)) (vec s .x1 off k) (vec s .x2 off k)

def Keeps (s u : S) : Prop :=
  Frame s u vs gs ∧ u.vg.mem = s.vg.mem ∧ u.vg.gpr .x0 = s.vg.gpr .x0 ∧
  u.vg.gpr .x3 = s.vg.gpr .x3 ∧ u.vg.v .v0 = s.vg.v .v0 ∧ u.vg.v .v1 = s.vg.v .v1

theorem Keeps.trans {s u v : S} (a : Keeps s u) (b : Keeps u v) : Keeps s v := by
  obtain ⟨f, m, x, y, p, q⟩ := a
  obtain ⟨f', m', x', y', p', q'⟩ := b
  exact ⟨f.trans f', m'.trans m, x'.trans x, y'.trans y, p'.trans p, q'.trans q⟩

theorem Readable.parts {s : S} {r : Reg} {o : Nat} (a : Readable s r o) :
    let rd := s.vg.rd ++ s.vg.wr
    let p := s.vg.gpr r
    InRegions rd (p + BitVec.ofNat 64 o) 16 ∧
    InRegions rd (p + BitVec.ofNat 64 (o + 16)) 16 ∧
    InRegions rd (p + BitVec.ofNat 64 (o + 32)) 16 ∧
    InRegions rd (p + BitVec.ofNat 64 (o + 48)) 16 := by
  exact ⟨a 0 (by decide), a 1 (by decide), a 2 (by decide), a 3 (by decide)⟩

theorem first_run (s : S) (a : Readable s .x1 0) (b : Readable s .x2 0) :
    ∃ u, Runs firstRow s u ∧ Keeps s u ∧ u.vg.gpr .x1 = s.vg.gpr .x1 + 64 ∧
      u.vg.gpr .x2 = s.vg.gpr .x2 + 64 ∧ Products .smull s u 0 := by
  obtain ⟨a0, a1, a2, a3⟩ := a.parts
  obtain ⟨b0, b1, b2, b3⟩ := b.parts
  simp only [Nat.reduceAdd, BitVec.add_zero] at a0 a1 a2 a3 b0 b1 b2 b3
  simp only [firstRow, products, List.cons_append, List.nil_append]
  apply run
  · rw [execBlock_acc]
    a64_run [VG.AArch64.addr, BitVec.ofNat_eq_ofNat]
    rfl
  · unfold Keeps vs gs
    a64_out
    intro k hk
    interval_cases k <;> constructor <;> simp [lo, hi, vec]

theorem row_run (s : S) (o : Nat) (align : o % 16 = 0) (bound : o < 7168)
    (a : Readable s .x1 o) (b : Readable s .x2 o) :
    ∃ u, Runs (row o) s u ∧ Keeps s u ∧ u.vg.gpr .x1 = s.vg.gpr .x1 ∧
      u.vg.gpr .x2 = s.vg.gpr .x2 ∧ Products .smlal s u o := by
  obtain ⟨a0, a1, a2, a3⟩ := a.parts
  obtain ⟨b0, b1, b2, b3⟩ := b.parts
  simp only [row, products, List.cons_append, List.nil_append]
  apply run
  · rw [execBlock_acc]
    a64_run [VG.AArch64.addr, show o + 16 < 65536 by omega, show o + 32 < 65536 by omega,
      show o + 48 < 65536 by omega, show o < 65536 by omega, align,
      show (o + 16) % 16 = 0 by omega, show (o + 32) % 16 = 0 by omega,
      show (o + 48) % 16 = 0 by omega]
    rfl
  · unfold Keeps vs gs
    a64_out
    intro k hk
    interval_cases k <;> constructor <;> simp [lo, hi, vec]

def red (a b q inv : BitVec 128) : BitVec 128 :=
  let t := VArr.s4.map2 (fun _ x y => x * y) (VPermOp.uzp1.eval .s4 a b) inv
  VPermOp.uzp2.eval .s4 (SMulLong.smlsl.eval false a t q) (SMulLong.smlsl.eval true b t q)

theorem get_word (a b c d : BitVec 32) :
    vword (ofVWords a b c d) 0 = a ∧ vword (ofVWords a b c d) 1 = b ∧
    vword (ofVWords a b c d) 2 = c ∧ vword (ofVWords a b c d) 3 = d := by
  unfold vword ofVWords
  bv_decide

theorem subword {w : Nat} (x : BitVec 128) (a b c off : Nat) (h : b + w ≤ c) (e : a + b = off) :
    (x.extractLsb' a c).extractLsb' b w = x.extractLsb' off w := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb', decide_eq_true hj, Bool.true_and,
    decide_eq_true (show b+j < c by omega), ← Nat.add_assoc, e]

theorem unzip (a b : BitVec 128) (j : Nat) (hj : j < 4) :
    vword (VPermOp.uzp1.eval .s4 a b) j = (wide a b j).extractLsb' 0 32 ∧
    vword (VPermOp.uzp2.eval .s4 a b) j = (wide a b j).extractLsb' 32 32 := by
  interval_cases j <;>
    simp [VPermOp.eval, VArr.lanes, VArr.ofLanes, List.range_succ, wide, get_word] <;>
    constructor <;> symm <;> apply subword <;> decide

theorem red_lane (a b : BitVec 128) (j : Nat) (hj : j < 4) :
    vword (red a b (splat 8380417) (splat 58728449)) j = accReduce (wide a b j) := by
  have mul (x : BitVec 128) (y : BitVec 32) :
      vword (VArr.s4.map2 (fun _ u v => u * v) x (splat y)) j = vword x j * y := by
    interval_cases j <;> simp [VArr.map2, splat, get_word]
  have q : vword (splat 8380417) j = 8380417 := by interval_cases j <;> decide
  unfold red
  dsimp only
  rw [(unzip _ _ j hj).2, product_lane _ _ _ _ _ j hj]
  simp only [mul, q, (unzip a b j hj).1]
  rfl

set_option maxHeartbeats 1000000 in
theorem reduce_run (s : S) : ∃ u, Runs reductions s u ∧ Keeps s u ∧
    u.vg.gpr .x1 = s.vg.gpr .x1 ∧ u.vg.gpr .x2 = s.vg.gpr .x2 ∧
    ∀ k < 4, u.vg.v (dst k) = red (s.vg.v (lo k)) (s.vg.v (hi k)) (s.vg.v .v0) (s.vg.v .v1) := by
  simp only [reductions, reduce, List.cons_append, List.nil_append]
  apply run
  · rw [execBlock_acc]
    a64_run [BitVec.setWidth_eq]
    rfl
  · unfold Keeps vs gs
    a64_out
    intro k hk
    interval_cases k <;> rfl

def storeFour (m : Mem) (a : Addr) (f : Nat → BitVec 128) :=
  (((m.write (a + 16) 16 (f 1)).write (a + 32) 16 (f 2)).write (a + 48) 16 (f 3)).write a 16 (f 0)

theorem store_run (s : S) (h : InRegions s.vg.wr (s.vg.gpr .x0) 64) :
    ∃ u, Runs stores s u ∧ Frame s u vs gs ∧
      u.vg.mem = storeFour s.vg.mem (s.vg.gpr .x0) (fun k => s.vg.v (dst k)) ∧
      u.vg.gpr .x0 = s.vg.gpr .x0 + 64 ∧ u.vg.gpr .x1 = s.vg.gpr .x1 ∧ u.vg.gpr .x2 = s.vg.gpr .x2 ∧
      u.vg.gpr .x3 = s.vg.gpr .x3 - 4 ∧ u.vg.v .v0 = s.vg.v .v0 ∧ u.vg.v .v1 = s.vg.v .v1 := by
  have h0 := InRegions.sub h 0 16 (by decide)
  have h1 := InRegions.sub h 16 16 (by decide)
  have h2 := InRegions.sub h 32 16 (by decide)
  have h3 := InRegions.sub h 48 16 (by decide)
  rw [BitVec.add_zero] at h0
  unfold stores
  apply run
  · rw [execBlock_acc]
    a64_run [VG.AArch64.addr]
    rfl
  · unfold vs gs
    rw [show s.vg.gpr .x3 - 4 = adcV (s.vg.gpr .x3) (~~~(4#64)) true by unfold adcV; bv_decide]
    a64_out

end rind.aarch64.acc
