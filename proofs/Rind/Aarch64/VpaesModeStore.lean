module
public import Rind.Aarch64.VpaesMode
@[expose] public section

/-! Each iteration stores one or two results before decrementing
the public count, in blocks for CTR and bytes for CBC. -/

open VG VG.AArch64 Rind.AArch64.Vpaes rind.aarch64.asm rind.vale
open rind.aarch64.gcm8x192 (storeBlocks)

namespace rind.aarch64.vpaes

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

variable {j : Job} {i k : Nat} {s u : S}

def batch (pair : Bool) := if pair then 2 else 1

def Layout.access (l : Layout) (i : Nat) (pair : Bool) :=
  if pair then [Leak.addr (l.ptr i),.addr (l.ptr (i+1))] else [Leak.addr (l.ptr i)]

structure Tested (j : Job) (i : Nat) (s : S) : Prop extends AtBlock j i s where
  hi : I.eval (.flags .hi) s = some (decide (i < j.n))
  ls : I.eval (.flags .ls) s = some (decide (j.n ≤ i))

theorem Walk.store (p : Walk j i s) (h : Valid j) (pair : Bool) (hi : i+batch pair ≤ j.n)
    (v0 : s.vg.v .v0 = j.out i) (v1 : pair → s.vg.v .v1 = j.out (i+1)) :
    ∃ u, execBlock I [.st1 (batch pair) .b16 .v0 .x1 true] s = some (u, j.access i pair) ∧
      u.vg.gpr .x1 = j.ptr (i+batch pair) ∧ u.vg.mem = j.mem (i+batch pair) ∧ Frame s u [] [.x1] := by
  have w := p.write h (k := 0) (by unfold batch at hi; split at hi <;> omega)
  cases pair
  · apply ex_of_eq
    · rw [execBlock_acc]
      a64_run [batch, Rind.AArch64.stVecs, Rind.AArch64.advance, p.dst, p.mem, v0,
        Nat.reduceLeDiff, eq_self_iff_true, ite_true, w]
      rfl
    · simp [Layout.access]
    · exact ⟨ptr_next _ _, rfl, by a64_out⟩
  · have w' := p.write h (k := 1) (by change i+2 ≤ j.n at hi; omega)
    rw [← ptr_next] at w'
    apply ex_of_eq
    · rw [execBlock_acc]
      a64_run [batch, Rind.AArch64.stVecs, Rind.AArch64.advance, p.dst, p.mem, v0, v1 rfl,
        VReg.succ, Nat.reduceLeDiff, eq_self_iff_true, ite_true, w, w']
      rfl
    · simp [Layout.access,List.range_succ]; exact ptr_next _ _
    · refine ⟨ptr_pair _ _, ?_, by a64_out⟩
      simp only [mem_write, mem_setMem, ptr_next]
      rfl

def subCount (s : S) (n : Nat) : S :=
  {s with vg := s.vg.addWithCarry .x .x12 (s.vg.gpr .x12) (~~~(BitVec.ofNat 64 n)) true}

theorem decrement_flags (s : S) (n a : Nat) (ha : a < 2^64) (hn : n ≤ a)
    (x : s.vg.gpr .x12 = BitVec.ofNat 64 a) :
    (subCount s n).vg.gpr .x12 = BitVec.ofNat 64 (a-n) ∧
    I.eval (.flags .hi) (subCount s n) = some (decide (n < a)) ∧
    I.eval (.flags .ls) (subCount s n) = some (decide (a ≤ n)) := by
  have sub : adcV (s.vg.gpr .x12) (~~~(BitVec.ofNat 64 n)) true = BitVec.ofNat 64 (a-n) := by
    rw [x,adcV,BitVec.add_assoc, show BitVec.ofNat 64 true.toNat = 1#64 from rfl,
      ← BitVec.neg_eq_not_add, BitVec.add_neg_eq_sub]
    bv_omega
  have c : (subCount s n).vg.c = true := by
    rw [subCount,c_addWithCarry,carry,x,decide_eq_true_iff]
    simp only [BitVec.toNat_not,BitVec.toNat_ofNat,Bool.toNat_true]
    omega
  have z : (subCount s n).vg.zf = decide (a = n) := by
    change decide (adcV (s.vg.gpr .x12) (~~~(BitVec.ofNat 64 n)) true = 0) = _
    rw [sub]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    bv_omega
  refine ⟨by simp only [subCount,gpr_addWithCarry,↓reduceIte,sub], ?_⟩
  change some ((subCount s n).vg.c && !(subCount s n).vg.zf) = _ ∧
    some (!((subCount s n).vg.c && !(subCount s n).vg.zf)) = _
  rw [c,z]
  rcases hn.eq_or_lt with rfl | lt
  · simp
  · simp [lt, ne_of_gt lt, not_le_of_gt lt]

theorem Walk.advance (p : Walk j i s) (h : Valid j) (pair : Bool) (hi : i+batch pair ≤ j.n)
    (src : s.vg.gpr .x0 = j.ptr (i+batch pair)) (v0 : s.vg.v .v0 = j.out i)
    (v1 : pair → s.vg.v .v1 = j.out (i+1)) :
    ∃ v, execBlock I [.st1 (batch pair) .b16 .v0 .x1 true, .subsImm .x12 .x12 (j.mode.scale * batch pair)] s =
      some (v, j.access i pair) ∧ Tested j (i+batch pair) v ∧ v.vg.gpr .x6 = s.vg.gpr .x6 ∧ v.vg.v = s.vg.v := by
  obtain ⟨u,e,d,m,f⟩ := p.store h pair hi v0 v1
  let n := j.mode.scale * batch pair
  have small : n < 4096 := by unfold n Mode.scale batch; split <;> split <;> decide
  have step : execBlock I [.subsImm .x12 .x12 n] u = some (subCount u n,[]) := by
    rw [execBlock_acc]; a64_run [small]; rfl
  have scale : j.mode.scale = 1 ∨ j.mode.scale = 16 := by unfold Mode.scale; split <;> simp
  have hb := h.bound
  have val : u.vg.gpr .x12 = j.left i := (f.gpr _ (by decide)).trans p.left
  obtain ⟨rem,gt,le⟩ := decrement_flags u n (j.mode.scale*(j.n-i))
    (by rcases scale with t|t <;> rw [t] <;> omega)
    (Nat.mul_le_mul_left _ (by omega)) val
  have eq : j.mode.scale*(j.n-i) - n = j.mode.scale*(j.n-(i+batch pair)) := by
    rw [show j.n-(i+batch pair) = j.n-i-batch pair by omega, Nat.mul_sub_left_distrib _ (j.n-i) (batch pair)]
  have g : n < j.mode.scale*(j.n-i) ↔ i+batch pair < j.n := by
    unfold n; rcases scale with t|t <;> rw [t] <;> omega
  have l : j.mode.scale*(j.n-i) ≤ n ↔ j.n ≤ i+batch pair := by omega
  rw [eq] at rem
  simp only [g] at gt
  simp only [l] at le
  have fr : Frame u (subCount u n) [] [.x12] := by unfold subCount; a64_out
  have regs := (p.toRegs.step f (by simp) (by decide)).step fr (by simp) (by decide)
  refine ⟨_, by simpa using execBlock_append_of e step,
    ⟨⟨⟨regs, m, (fr.gpr .x1 (by decide)).trans d, rem⟩,
      (fr.gpr .x0 (by decide)).trans ((f.gpr .x0 (by decide)).trans src)⟩,gt,le⟩,
    (fr.gpr .x6 (by decide)).trans (f.gpr .x6 (by decide)), ?_⟩
  exact funext fun r => (fr.v r (by simp)).trans (f.v r (by simp))

end rind.aarch64.vpaes

/-- info: 'rind.aarch64.vpaes.Walk.advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.Walk.advance
