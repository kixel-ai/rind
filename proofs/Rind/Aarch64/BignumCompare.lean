module
public import Rind.Aarch64.BignumLoops
public import RindIsa.AArch64.BignumCmpLt
public import RindIsa.AArch64.BignumEq
@[expose] public section

open VG VG.AArch64 Rind.AArch64 rind.aarch64.asm rind.aarch64.bignum

namespace rind.aarch64

/-! Both comparisons handle two independent lengths. Equality walks backwards
to the shorter length and then to zero. Less-than walks forwards through the
common prefix and then the longer input's remaining limbs. -/

namespace bignum

def Inputs (m n : Nat) (s : S) := Read s .x1 m ∧ Read s .x3 n

private theorem Limbs.take {rs : List Region} {x : Addr} {k m : Nat}
    (h : Limbs rs x m) (le : k ≤ m) : Limbs rs x k := by
  exact ⟨fun hk => h.1 (lt_of_lt_of_le hk le), by have := h.2.1; omega,
    fun i hi => h.2.2 _ (lt_of_lt_of_le hi le)⟩

private theorem ge (x y : Addr) :
    carry x (~~~y) true = decide (y.toNat ≤ x.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp [carry]; bv_omega

private theorem eqFlag (x y : Addr) :
    decide (adcV x (~~~y) true = 0) = decide (x.toNat = y.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  change x + ~~~y + 1#64 = 0 ↔ _
  bv_omega

private theorem neFlag {x y : Addr} {p : Prop} [Decidable p] (h : x.toNat ≠ y.toNat ↔ p) :
    some (!decide (adcV x (~~~y) true = 0)) = some (decide p) := by
  rw [eqFlag]
  simp [← h]

end bignum

namespace bignumEq
open BignumEq

def Pre (s : S) := Inputs (num s .x0) (num s .x2) s

private def Common (m n : Nat) (s : S) :=
  Inputs m n s ∧ num s .x0 ≤ m ∧ num s .x0 ≤ n

private theorem trim (s : S) (h : Pre s) : WP I
    (.seq (.block [.movZero .x5, .cmpReg .x0 .x2]) (.ite (.flags .hs) xTop yTop))
    s (Common (num s .x0) (num s .x2)) := by
  let m := num s .x0
  let n := num s .x2
  apply WP.seq
  limb_block
  refine WP.ite (decide (n ≤ m)) (congrArg some (ge (s.vg.gpr .x0) (s.vg.gpr .x2))) ?_ ?_
  · intro hs
    have le := of_decide_eq_true hs
    refine WP.ite (decide (m = n)) (congrArg some (eqFlag (s.vg.gpr .x0) (s.vg.gpr .x2))) ?_ ?_
    · intro he
      exact .block_nil ⟨h, le_rfl, le_of_eq (of_decide_eq_true he)⟩
    intro ne
    have pos : 0 < m-n := by simp at ne; omega
    refine walkTo (fun j t => Inputs m n t ∧ num t .x0 = m-j ∧ num t .x2 = n) pos ?_ ?_ ?_
    · exact ⟨h, rfl, rfl⟩
    · rintro j t hj ⟨p, a, b⟩
      have sub := dec a (show j < m by omega)
      have rd := p.1.scaled (show (t.vg.gpr .x0 - 1).toNat < m by omega)
      limb_block
      refine ⟨⟨p, sub, b⟩, ?_⟩
      exact neFlag (x := t.vg.gpr .x0 - 1) (y := t.vg.gpr .x2) (by unfold num at b; omega)
    rintro t ⟨p, a, _⟩
    exact ⟨p, by omega, by omega⟩
  intro lt
  have pos : 0 < n-m := by simp at lt; omega
  refine walkTo (fun j t => Inputs m n t ∧ num t .x0 = m ∧ num t .x2 = n-j) pos ?_ ?_ ?_
  · exact ⟨h, rfl, rfl⟩
  · rintro j t hj ⟨p, a, b⟩
    have sub := dec b (show j < n by omega)
    have rd := p.2.scaled (show (t.vg.gpr .x2 - 1).toNat < n by omega)
    limb_block
    refine ⟨⟨p, a, sub⟩, ?_⟩
    exact neFlag (x := t.vg.gpr .x0) (y := t.vg.gpr .x2 - 1) (by unfold num at a; omega)
  rintro t ⟨p, a, _⟩
  exact ⟨p, a.le, by omega⟩

theorem wp (s : S) (h : Pre s) : WP I prog s (fun _ => True) := by
  obtain ⟨_, t, pre, p⟩ := trim s h
  let k := num t .x0
  have finish : WP I (.seq common (.block [.cmpZr .x5, .csetEq .x0])) t (fun _ => True) := by
    apply WP.seq
    refine WP.ite _ (zero t .x0) ?_ ?_
    · intro _
      apply WP.block_nil
      limb_block
      trivial
    intro ne
    have pos : 0 < k := by simp at ne; omega
    refine walkTo (fun j u => Read u .x1 k ∧ Read u .x3 k ∧ num u .x0 = k-j) pos ?_ ?_ ?_
    · exact ⟨p.1.1.take p.2.1, p.1.2.take p.2.2, rfl⟩
    · rintro j u hj ⟨a, b, cnt⟩
      have sub := dec cnt hj
      have idx : (u.vg.gpr .x0 - 1).toNat < k := by omega
      have ra := a.scaled idx
      have rb := b.scaled idx
      limb_block
      exact ⟨⟨a, b, sub⟩, latch _ sub⟩
    intro u _
    limb_block
    trivial
  obtain ⟨_, _, e, _⟩ := finish
  cases pre with
  | seq head branch => exact ⟨_, _, .seq head (.seq branch e), trivial⟩

end bignumEq
namespace bignumCmpLt
open BignumCmpLt

def Pre (s : S) := Inputs (num s .x0) (num s .x2) s

variable {m n : Nat} {s : S}

-- The two arms reuse different length registers for the common countdown.
private def Prefix (m n j x y : Nat) (s : S) :=
  Inputs m n s ∧ num s .x4 = j ∧ num s .x0 = x ∧ num s .x2 = y

private theorem inc {x : Addr} {i k : Nat} (hx : x.toNat = i) (hi : i < k)
    (hk : k < 2^64) : (x+1).toNat = i+1 := by bv_omega

private theorem longerX (h : Inputs m n s) (hm : m < 2^64) (le : n ≤ m)
    (diff : num s .x0 = m-n) (len : num s .x2 = n) (start : num s .x4 = 0) :
    WP I xLonger s (fun _ => True) := by
  apply WP.seq
  refine WP.mono (Q := Prefix m n n (m-n) (n-n)) ?_ ?_
  · refine WP.ite _ (zero s .x2) ?_ ?_
    · intro e
      have z := of_decide_eq_true e
      exact .block_nil ⟨h, by omega, diff, by omega⟩
    intro ne
    have pos : 0 < n := by simp at ne; omega
    refine walkTo (fun j => Prefix m n j (m-n) (n-j)) pos ⟨h, start, diff, len⟩ ?_ (fun _ p => p)
    rintro j t hj ⟨p, idx, cnt⟩
    have a := p.1.scaled (idx.trans_lt (lt_of_lt_of_le hj le))
    have b := p.2.scaled (idx.trans_lt hj)
    have sub := dec cnt.2 hj
    limb_block
    exact ⟨⟨p, inc idx (lt_of_lt_of_le hj le) hm, cnt.1, sub⟩, latch _ sub⟩
  rintro u ⟨p, idx, cnt⟩
  apply WP.seq
  refine WP.mono (Q := fun _ => True) ?_ ?_
  · refine WP.ite _ (zero u .x0) (fun _ => .block_nil trivial) ?_
    intro ne
    have pos : 0 < m-n := by simp at ne; have := cnt.1; omega
    refine walkTo (fun j t => Read t .x1 m ∧ num t .x4 = n+j ∧ num t .x0 = m-n-j)
      pos ⟨p.1, idx, cnt.1⟩ ?_ (fun _ _ => trivial)
    rintro j t hj ⟨q, i, c⟩
    have hi : n+j < m := by omega
    have a := q.scaled (i.trans_lt hi)
    have sub := dec c hj
    apply WP.block_append (M := I) (l₁ := [.ldrRegShl .x5 .x1 .x4])
      (l₂ := [.sbcsFlags .x5, .vg (.addImm .x .x4 .x4 1), .vg (.subImm .x .x0 .x0 1)])
    limb_block
    apply borrow
    intro ones
    limb_block
    exact ⟨⟨q, inc i hi hm, sub⟩, latch _ sub⟩
  intro _ _
  limb_block
  trivial

private theorem longerY (h : Inputs m n s) (hn : n < 2^64) (lt : m < n)
    (diff : s.vg.gpr .x0 = BitVec.ofNat 64 m - s.vg.gpr .x2)
    (len : num s .x2 = n) (start : num s .x4 = 0) :
    WP I yLonger s (fun _ => True) := by
  have restore : (adcV (s.vg.gpr .x0) (s.vg.gpr .x2) false).toNat = m := by
    change (s.vg.gpr .x0 + s.vg.gpr .x2 + 0#64).toNat = m
    rw [diff, BitVec.sub_add_cancel, BitVec.add_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans lt hn)]
  have sub : (s.vg.gpr .x2 - adcV (s.vg.gpr .x0) (s.vg.gpr .x2) false).toNat = n-m := by
    unfold num at len; bv_omega
  apply WP.seq
  limb_block
  apply WP.seq
  refine WP.mono (Q := Prefix m n m (m-m) (n-m)) ?_ ?_
  · refine WP.ite (decide (m = 0)) ?_ ?_ ?_
    · change some (decide ((adcV (s.vg.gpr .x0) (s.vg.gpr .x2) false).toNat = 0)) = _
      rw [restore]
    · intro e
      have z := of_decide_eq_true e
      exact .block_nil ⟨h, start.trans z.symm, restore.trans (by omega), len.trans (by omega)⟩
    intro ne
    have pos : 0 < m := by simp at ne; omega
    apply WP.seq
    limb_block
    refine walkTo (fun j => Prefix m n j (m-j) (n-m)) pos ?_ ?_ (fun _ p => p)
    · exact ⟨h, start, restore, sub⟩
    rintro j t hj ⟨p, idx, cnt⟩
    have a := p.1.scaled (idx.trans_lt hj)
    have b := p.2.scaled (idx.trans_lt (lt_trans hj lt))
    have d := dec cnt.1 hj
    limb_block
    exact ⟨⟨p, inc idx (lt_trans hj lt) hn, d, cnt.2⟩, latch _ d⟩
  rintro u ⟨p, idx, cnt⟩
  have pos : 0 < n-m := by omega
  apply WP.seq
  refine walkTo (fun j t => Read t .x3 n ∧ num t .x4 = m+j ∧ num t .x2 = n-m-j)
    pos ⟨p.2, idx, cnt.2⟩ ?_ ?_
  · rintro j t hj ⟨q, i, c⟩
    have hi : m+j < n := by omega
    have a := q.scaled (i.trans_lt hi)
    have d := dec c hj
    limb_block
    exact ⟨⟨q, inc i hi hn, d⟩, latch _ d⟩
  intro _ _
  limb_block
  trivial

theorem wp (s : S) (h : Pre s) : WP I prog s (fun _ => True) := by
  let x := s.vg.gpr .x0
  let y := s.vg.gpr .x2
  have d : adcV x (~~~y) true = x-y := by
    change x + ~~~y + 1#64 = x-y
    bv_omega
  apply WP.seq
  limb_block
  refine WP.ite (!decide (y.toNat ≤ x.toNat)) ?_ ?_ ?_
  · exact congrArg (fun b => some (!b)) (ge x y)
  · intro lt
    simp at lt
    refine longerY (m := x.toNat) (n := y.toNat) ?_ y.isLt lt ?_ rfl rfl
    · exact h
    · rw [BitVec.ofNat_toNat]
      exact d
  intro le
  simp at le
  refine longerX (m := x.toNat) (n := y.toNat) ?_ x.isLt le ?_ rfl rfl
  · exact h
  · change (adcV x (~~~y) true).toNat = _
    rw [d]; bv_omega

end bignumCmpLt
end rind.aarch64
