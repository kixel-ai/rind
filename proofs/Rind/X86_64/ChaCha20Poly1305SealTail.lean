module
public import Rind.X86_64.ChaCha20Poly1305AvxTail
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad rind.spec.poly1305
open Rind.X86_64.ChaCha20Poly1305 SealAvx2

/-!
# The AVX2 seal's 512-byte tail

From the initial batch there are 448 bytes to hash, so the first eight
rounds hash three blocks each, then two rounds hash two each. After a
main batch the cursor has already advanced past two hashes, leaving
480 bytes. All ten rounds then hash three blocks each.
-/

namespace rind.x86_64.chacha20poly1305asm.Interleave.AvxTail

def sealBody : Prog I := seqs [.block testqRcxRcx,
  .ite .le (.block []) (.block tail512RoundsAnd3xhash), .block tail512RoundsAnd2xhash]

def sealOuter : Prog I := seqs [.loop sealBody .g, .block tail512RoundsAnd2xhash_1]

private def sealInv (s : S) (r0 r1 : Addr) (a b q j : Nat) (t : S) :=
  Inv true s r0 r1 a j (2 * j + min j b) t ∧
    t.vg.gpr .rcx = BitVec.ofNat 64 b - BitVec.ofNat 64 j ∧ t.vg.gpr .r8 = BitVec.ofNat 64 (10 - b - q)

variable {s : S} {r0 r1 : Addr} {a b q j : Nat} {t : S}

private theorem step (k : Setup true s r0 r1 (20 + b)) (hb : 1 ≤ b ∧ b ≤ 10)
    (h : sealInv s r0 r1 a b q j t) (hj : j < 10) :
    ∃ u w, Exec I sealBody t w u ∧ I.eval .g u = some (decide (j + 1 < b)) ∧
      sealInv s r0 r1 a b q (j + 1) u := by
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
  have hv : Inv true s r0 r1 a j (2 * j + min j b) v := h.1.flags v rfl
  have opt : ∃ u w, Exec I (.ite .le (.block []) (.block tail512RoundsAnd3xhash)) v w u ∧
      Inv true s r0 r1 a j (2 * j + min (j + 1) b) u ∧ u.vg.gpr .rcx = x ∧ u.vg.gpr .r8 = t.vg.gpr .r8 := by
    by_cases skip : b ≤ j
    · rw [min_eq_right skip] at hv
      rw [min_eq_right (by omega : b ≤ j + 1)]
      exact ⟨v, _, Exec.iteT (by simpa [skip] using le) (Exec.block rfl), hv, rfl, rfl⟩
    · obtain ⟨u, _, run, hu, cnt, r8⟩ := one k hv (by omega)
      rw [show 2 * j + min (j + 1) b = 2 * j + min j b + 1 by omega]
      exact ⟨u, _, Exec.iteF (by simpa [skip] using le) run, hu, cnt, r8 rfl⟩
  obtain ⟨u, _, eu, hu, cnt, r8⟩ := opt
  obtain ⟨out, _, eo, ho, co, go⟩ := pair k hu (by omega)
  obtain ⟨r8', flag⟩ := go rfl
  refine ⟨out, _, Exec.seq (Exec.block e) (Exec.seq eu eo), ?_, ?_, ?_, r8'.trans (r8.trans h.2.2)⟩
  · have table : ∀ i : Fin 21, let y := BitVec.ofNat 64 i.val - 10
      some (!(y - 1 == 0) && (y - 1).msb == subOverflow y 1 (y - 1)) = some (decide (11 < i.val)) := by
        decide +kernel
    simpa only [cnt, count, table i, show 11 < i.val ↔ j + 1 < b by simp only [i]; omega] using flag
  · rw [show 2 * (j + 1) + min (j + 1) b = 2 * j + min (j + 1) b + 2 by omega]
    exact ho
  · simp only [co, cnt, ↓reduceIte, x, h.2.1, BitVec.ofNat_add]
    bv_omega

private theorem inner (k : Setup true s r0 r1 (20 + b)) (hb : 1 ≤ b ∧ b ≤ 10)
    (h : sealInv s r0 r1 a b q (if q = 0 then 0 else b + q - 1) t) (hq : q ≤ 10 - b) :
    ∃ u w, Exec I (.loop sealBody .g) t w u ∧ sealInv s r0 r1 a b q (b + q) u := by
  by_cases zero : q = 0
  · subst q
    simp only [ite_true, Nat.add_zero] at h ⊢
    refine loop_exists (sealInv s r0 r1 a b 0) b ?_ (b - 1) 0 t (by omega) h
    intro j v hv hj
    exact step k hb hv (by omega)
  · rw [ite_eq_right zero] at h
    obtain ⟨u, _, e, flag, hu⟩ := step k hb h (by omega)
    rw [show b + q - 1 + 1 = b + q by omega] at hu flag
    exact ⟨u, _, Exec.loopExit e (by simpa using flag), hu⟩

private theorem outerStep (k : Setup true s r0 r1 (20 + b)) (hb : 1 ≤ b ∧ b ≤ 10)
    (h : sealInv s r0 r1 a b q (if q = 0 then 0 else b + q - 1) t) (hq : q ≤ 10 - b) :
    ∃ u w, Exec I sealOuter t w u ∧ I.eval .ge u = some (decide (q + 1 < 11 - b)) ∧
      Inv true s r0 r1 a (b + q) (2 * (b + q) + min (b + q) b) u ∧
      u.vg.gpr .rcx = BitVec.ofNat 64 b - BitVec.ofNat 64 (b + q) ∧
      u.vg.gpr .r8 = BitVec.ofNat 64 (10 - b - q) - 1 := by
  obtain ⟨v, _, ev, hv⟩ := inner k hb h hq
  let u : S := { v with vg := decR v.vg .r8 }
  have e : execBlock I tail512RoundsAnd2xhash_1 v = some (u, []) := dec_eq v .r8
  have vec : u = mix u (vectors s (b + q)) := by
    change mix u v = mix u (vectors s (b + q))
    rw [hv.1.frame.vec]
    rfl
  refine ⟨u, _, Exec.seq ev (Exec.block e), ?_, ⟨⟨vec, hv.1.frame.bp⟩, ?_, hv.1.ptr,
    ⟨hv.1.acc.lt, hv.1.acc.mod⟩⟩, hv.2.1, congrArg (· - 1) hv.2.2⟩
  · let x := v.vg.gpr .r8
    change some ((x - 1).msb == subOverflow x 1 (x - 1)) = _
    have table : ∀ i : Fin 10, let y := BitVec.ofNat 64 i.val
      some ((y - 1).msb == subOverflow y 1 (y - 1)) = some (decide (0 < i.val)) := by decide +kernel
    unfold x
    rw [hv.2.2, table ⟨10 - b - q, by omega⟩]
    simp only [show 0 < 10 - b - q ↔ q + 1 < 11 - b by omega]
  · intro r hr
    have ne : r ≠ .r8 := fun eq => hr (by simp [eq])
    simp only [u, gpr_decR, ne, ↓reduceIte, hv.1.keep r hr]

/-- The nested seal loop runs ten double rounds and hashes 20 + b blocks,
where b is the initial RCX count (8 or 10). -/
theorem seal_rounds (k : Setup true s r0 r1 (20 + b)) (hb : 1 ≤ b ∧ b ≤ 10)
    (acc : Acc s a) (cnt : s.vg.gpr .rcx = BitVec.ofNat 64 b)
    (r8 : s.vg.gpr .r8 = BitVec.ofNat 64 (10 - b)) :
    ∃ u w, Exec I (.loop sealOuter .ge) s w u ∧ Inv true s r0 r1 a 10 (20 + b) u ∧
      u.vg.gpr .rcx = BitVec.ofNat 64 b - 10 ∧ u.vg.gpr .r8 = -1 := by
  have run : ∀ m q t, q + m = 10 - b → sealInv s r0 r1 a b q (if q = 0 then 0 else b + q - 1) t →
      ∃ u w, Exec I (.loop sealOuter .ge) t w u ∧ Inv true s r0 r1 a 10 (20 + b) u ∧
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
      have next : sealInv s r0 r1 a b (q + 1) (if q + 1 = 0 then 0 else b + (q + 1) - 1) u := by
        rw [ite_eq_right (by omega : q + 1 ≠ 0), show b + (q + 1) - 1 = b + q by omega]
        refine ⟨hu, c, ?_⟩
        rw [r, show 10 - b - q = 10 - b - (q + 1) + 1 by omega, BitVec.ofNat_add]
        exact BitVec.add_sub_cancel _ _
      obtain ⟨out, _, eo, result⟩ := ih (q + 1) u (by omega) next
      exact ⟨out, _, Exec.loopNext e (by simpa [show q + 1 < 11 - b by omega] using flag) eo, result⟩
  exact run (10 - b) 0 s (by omega) ⟨initial true r0 r1 acc, by simpa using cnt, r8⟩

end rind.x86_64.chacha20poly1305asm.Interleave.AvxTail

/-- info: 'rind.x86_64.chacha20poly1305asm.Interleave.AvxTail.seal_rounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pshufb16._native.bv_decide.ax_1_48,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pshufb8._native.bv_decide.ax_1_48,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot12b._native.bv_decide.ax_1_45,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot7b._native.bv_decide.ax_1_45] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.Interleave.AvxTail.seal_rounds
