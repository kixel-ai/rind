module
public import Rind.X86_64.ChaCha20Poly1305AvxTail
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad rind.spec.poly1305
open Rind.X86_64.ChaCha20Poly1305 SealAvx2

/-!
# Seal tail loop control

All seven tails count down the same two signed counters. Each double
round hashes one block on SSE4.1 or two on AVX2. A positive RCX adds
one more hash before that round. Once RCX reaches zero the inner loop
runs exactly once per remaining outer iteration.
-/

namespace rind.x86_64.chacha20poly1305asm.Interleave

/-- The two blocks of a seal tail and its invariant after j rounds and n hashes. -/
structure SealLoop where
  extra : List Ins
  fused : List Ins
  rate : Nat
  inv : Nat → Nat → S → Prop

namespace SealLoop

def body (p : SealLoop) : Prog I := seqs [.block testqRcxRcx,
  .ite .le (.block []) (.block p.extra), .block p.fused]

def outer (p : SealLoop) : Prog I := seqs [.loop p.body .g, .block [.dec .r8]]

/-- The control proof needs only the effects on the counters and flags. -/
structure Runs (p : SealLoop) (b : Nat) : Prop where
  test : ∀ {j n t}, p.inv j n t → ∀ u : S, u.vg.gpr = t.vg.gpr → p.inv j n (mix u t)
  dec : ∀ {j n t}, p.inv j n t → p.inv j n { t with vg := decR t.vg .r8 }
  one : ∀ {j n t}, p.inv j n t → n < p.rate * 10 + b →
    ∃ u w, Exec I (.block p.extra) t w u ∧ p.inv j (n + 1) u ∧
      u.vg.gpr .rcx = t.vg.gpr .rcx ∧ u.vg.gpr .r8 = t.vg.gpr .r8
  round : ∀ {j n t}, p.inv j n t → n + p.rate ≤ p.rate * 10 + b →
    ∃ u w, Exec I (.block p.fused) t w u ∧ p.inv (j + 1) (n + p.rate) u ∧
      u.vg.gpr .rcx = t.vg.gpr .rcx - 1 ∧ u.vg.gpr .r8 = t.vg.gpr .r8 ∧
      I.eval .g u = some (!(t.vg.gpr .rcx - 1 == 0) && (t.vg.gpr .rcx - 1).msb ==
        subOverflow (t.vg.gpr .rcx) 1 (t.vg.gpr .rcx - 1))

private def sealInv (p : SealLoop) (b q j : Nat) (t : S) :=
  p.inv j (p.rate * j + min j b) t ∧
    t.vg.gpr .rcx = BitVec.ofNat 64 b - BitVec.ofNat 64 j ∧ t.vg.gpr .r8 = BitVec.ofNat 64 (10 - b - q)

variable {p : SealLoop} {b q j : Nat} {s t : S}

private theorem step (k : Runs p b) (hb : 1 ≤ b ∧ b ≤ 10)
    (h : sealInv p b q j t) (hj : j < 10) :
    ∃ u w, Exec I p.body t w u ∧ I.eval .g u = some (decide (j + 1 < b)) ∧
      sealInv p b q (j + 1) u := by
  let x := t.vg.gpr .rcx
  let v : S := { t with vg := arithFlags t.vg (x &&& x) false false }
  have e : execBlock I testqRcxRcx t = some (v, []) := rfl
  let i : Fin 21 := ⟨b + 10 - j, by omega⟩
  have count : x = BitVec.ofNat 64 i.val - 10 := by
    have sum := congrArg (BitVec.ofNat 64) (show i.val + j = b + 10 by simp only [i]; omega)
    rw [BitVec.ofNat_add, BitVec.ofNat_add] at sum
    unfold x
    rw [h.2.1]
    bv_omega
  have le : I.eval .le v = some (decide (b ≤ j)) := by
    change some ((x &&& x == 0) || (x &&& x).msb != false) = _
    have table : ∀ i : Fin 21, let y := BitVec.ofNat 64 i.val - 10
      some ((y &&& y == 0) || (y &&& y).msb != false) = some (decide (i.val ≤ 10)) := by decide +kernel
    simp only [count, table i, show i.val ≤ 10 ↔ b ≤ j by simp only [i]; omega]
  have hv : p.inv j (p.rate * j + min j b) v := k.test h.1 v rfl
  have opt : ∃ u w, Exec I (.ite .le (.block []) (.block p.extra)) v w u ∧
      p.inv j (p.rate * j + min (j + 1) b) u ∧ u.vg.gpr .rcx = x ∧ u.vg.gpr .r8 = t.vg.gpr .r8 := by
    by_cases skip : b ≤ j
    · rw [min_eq_right skip] at hv
      rw [min_eq_right (by omega : b ≤ j + 1)]
      exact ⟨v, _, Exec.iteT (by simpa [skip] using le) (Exec.block rfl), hv, rfl, rfl⟩
    · obtain ⟨u, _, run, hu, cnt, r8⟩ := k.one hv (by have := Nat.mul_le_mul_left p.rate (show j ≤ 10 by omega); omega)
      rw [show p.rate * j + min (j + 1) b = p.rate * j + min j b + 1 by omega]
      exact ⟨u, _, Exec.iteF (by simpa [skip] using le) run, hu, cnt, r8⟩
  obtain ⟨u, _, eu, hu, cnt, r8⟩ := opt
  have limit := Nat.mul_le_mul_left p.rate (show j + 1 ≤ 10 by omega)
  rw [Nat.mul_succ] at limit
  obtain ⟨out, _, eo, ho, co, r8', flag⟩ := k.round hu (by omega)
  refine ⟨out, _, Exec.seq (Exec.block e) (Exec.seq eu eo), ?_, ?_, ?_, r8'.trans (r8.trans h.2.2)⟩
  · have table : ∀ i : Fin 21, let y := BitVec.ofNat 64 i.val - 10
      some (!(y - 1 == 0) && (y - 1).msb == subOverflow y 1 (y - 1)) = some (decide (11 < i.val)) := by
        decide +kernel
    simpa only [cnt, count, table i, show 11 < i.val ↔ j + 1 < b by simp only [i]; omega] using flag
  · rw [show p.rate * (j + 1) + min (j + 1) b = p.rate * j + min (j + 1) b + p.rate by rw [Nat.mul_succ]; omega]
    exact ho
  · simp only [co, cnt, x, h.2.1, BitVec.ofNat_add]
    bv_omega

private theorem inner (k : Runs p b) (hb : 1 ≤ b ∧ b ≤ 10)
    (h : sealInv p b q (if q = 0 then 0 else b + q - 1) t) (hq : q ≤ 10 - b) :
    ∃ u w, Exec I (.loop p.body .g) t w u ∧ sealInv p b q (b + q) u := by
  by_cases zero : q = 0
  · subst q
    simp only [ite_true, Nat.add_zero] at h ⊢
    refine loop_exists (sealInv p b 0) b ?_ (b - 1) 0 t (by omega) h
    intro j v hv hj
    exact step k hb hv (by omega)
  · rw [ite_eq_right zero] at h
    obtain ⟨u, _, e, flag, hu⟩ := step k hb h (by omega)
    rw [show b + q - 1 + 1 = b + q by omega] at hu flag
    exact ⟨u, _, Exec.loopExit e (by simpa using flag), hu⟩

private theorem outerStep (k : Runs p b) (hb : 1 ≤ b ∧ b ≤ 10)
    (h : sealInv p b q (if q = 0 then 0 else b + q - 1) t) (hq : q ≤ 10 - b) :
    ∃ u w, Exec I p.outer t w u ∧ I.eval .ge u = some (decide (q + 1 < 11 - b)) ∧
      p.inv (b + q) (p.rate * (b + q) + min (b + q) b) u ∧
      u.vg.gpr .rcx = BitVec.ofNat 64 b - BitVec.ofNat 64 (b + q) ∧
      u.vg.gpr .r8 = BitVec.ofNat 64 (10 - b - q) - 1 := by
  obtain ⟨v, _, ev, hv⟩ := inner k hb h hq
  let u : S := { v with vg := decR v.vg .r8 }
  have e : execBlock I [.dec .r8] v = some (u, []) := dec_eq v .r8
  refine ⟨u, _, Exec.seq ev (Exec.block e), ?_, k.dec hv.1, hv.2.1, congrArg (· - 1) hv.2.2⟩
  · let x := v.vg.gpr .r8
    change some ((x - 1).msb == subOverflow x 1 (x - 1)) = _
    have table : ∀ i : Fin 10, let y := BitVec.ofNat 64 i.val
      some ((y - 1).msb == subOverflow y 1 (y - 1)) = some (decide (0 < i.val)) := by decide +kernel
    unfold x
    rw [hv.2.2, table ⟨10 - b - q, by omega⟩]
    simp only [show 0 < 10 - b - q ↔ q + 1 < 11 - b by omega]

/-- The nested loop runs ten double rounds and b extra hashes. -/
theorem correct (k : Runs p b) (hb : 1 ≤ b ∧ b ≤ 10)
    (init : p.inv 0 0 s) (cnt : s.vg.gpr .rcx = BitVec.ofNat 64 b)
    (r8 : s.vg.gpr .r8 = BitVec.ofNat 64 (10 - b)) :
    ∃ u w, Exec I (.loop p.outer .ge) s w u ∧ p.inv 10 (p.rate * 10 + b) u ∧
      u.vg.gpr .rcx = BitVec.ofNat 64 b - 10 ∧ u.vg.gpr .r8 = -1 := by
  have run : ∀ m q t, q + m = 10 - b → sealInv p b q (if q = 0 then 0 else b + q - 1) t →
      ∃ u w, Exec I (.loop p.outer .ge) t w u ∧ p.inv 10 (p.rate * 10 + b) u ∧
        u.vg.gpr .rcx = BitVec.ofNat 64 b - 10 ∧ u.vg.gpr .r8 = -1 := by
    intro m
    induction m with
    | zero =>
      intro q t eq h
      obtain ⟨u, _, e, flag, hu, c, r⟩ := outerStep k hb h (by omega)
      rw [show b + q = 10 by omega] at hu c
      rw [min_eq_right hb.2] at hu
      rw [show 10 - b - q = 0 by omega] at r
      exact ⟨u, _, Exec.loopExit e (by simpa [show ¬q + 1 < 11 - b by omega] using flag), hu, c, r⟩
    | succ m ih =>
      intro q t eq h
      obtain ⟨u, _, e, flag, hu, c, r⟩ := outerStep k hb h (by omega)
      have next : sealInv p b (q + 1) (if q + 1 = 0 then 0 else b + (q + 1) - 1) u := by
        rw [ite_eq_right (by omega : q + 1 ≠ 0), show b + (q + 1) - 1 = b + q by omega]
        refine ⟨hu, c, ?_⟩
        rw [r, show 10 - b - q = 10 - b - (q + 1) + 1 by omega, BitVec.ofNat_add]
        exact BitVec.add_sub_cancel _ _
      obtain ⟨out, _, eo, result⟩ := ih (q + 1) u (by omega) next
      exact ⟨out, _, Exec.loopNext e (by simpa [show q + 1 < 11 - b by omega] using flag) eo, result⟩
  exact run (10 - b) 0 s (by omega) ⟨by simpa using init, by simpa using cnt, r8⟩

end SealLoop

namespace AvxTail

/-- The 512-byte AVX2 tail hashes 448 or 480 bytes of previous output. -/
def schedule (s : S) (r0 r1 : Addr) (a : Nat) : SealLoop :=
  ⟨tail512RoundsAnd3xhash, tail512RoundsAnd2xhash, 2, Inv true s r0 r1 a⟩

theorem seal_rounds {s : S} {r0 r1 : Addr} {a b : Nat} (k : Setup true s r0 r1 (20 + b)) (hb : 1 ≤ b ∧ b ≤ 10)
    (acc : Acc s a) (cnt : s.vg.gpr .rcx = BitVec.ofNat 64 b)
    (r8 : s.vg.gpr .r8 = BitVec.ofNat 64 (10 - b)) :
    ∃ u w, Exec I (.loop (schedule s r0 r1 a).outer .ge) s w u ∧ Inv true s r0 r1 a 10 (20 + b) u ∧
      u.vg.gpr .rcx = BitVec.ofNat 64 b - 10 ∧ u.vg.gpr .r8 = -1 := by
  refine SealLoop.correct (p := schedule s r0 r1 a) ?_ hb (initial true r0 r1 acc) cnt r8
  constructor
  · exact fun h u e => Inv.flags h u e
  · intro j n t h
    change Inv true s r0 r1 a j n t at h
    let u := { t with vg := decR t.vg .r8 }
    have vec : u = mix u (vectors s j) := by
      change mix u t = mix u (vectors s j)
      rw [h.frame.vec]
      rfl
    refine ⟨⟨vec, h.frame.bp⟩, ?_, h.ptr, ⟨h.acc.lt, h.acc.mod⟩⟩
    intro r hr
    have ne : r ≠ .r8 := fun eq => hr (by simp [eq])
    simp only [gpr_decR, ne, ↓reduceIte, h.keep r hr]
  · intro j n t h lt
    obtain ⟨u, w, run, hu, c, x⟩ := one k (a := a) (j := j) (n := n) h lt
    exact ⟨u, w, run, hu, c, x rfl⟩
  · intro j n t h lt
    obtain ⟨u, w, run, hu, c, x⟩ := pair k (a := a) (j := j) (n := n) h lt
    exact ⟨u, w, run, hu, c, x rfl⟩

end AvxTail
end rind.x86_64.chacha20poly1305asm.Interleave

/-- info: 'rind.x86_64.chacha20poly1305asm.Interleave.AvxTail.seal_rounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pshufb16._native.bv_decide.ax_1_48,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pshufb8._native.bv_decide.ax_1_48,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot12b._native.bv_decide.ax_1_45,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot7b._native.bv_decide.ax_1_45] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.Interleave.AvxTail.seal_rounds
