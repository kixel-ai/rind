module
public import Rind.Armv7.P384Keygen
public import Rind.P384Multiples
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.armv7.nist

/-! The variable-base table consists of P through 16P, each in 18
little-endian words. Every addition in the construction adds P to
a distinct even multiple. -/

namespace rind.armv7.P384
open mid.p384
set_option exponentiation.threshold 400

abbrev W5Table := Std.Array U64 288#usize
private abbrev Points := Std.Array JacobianMontPoint 16#usize

def TabulatedW5 (X : p384Curve.Point) (t : W5Table) : Prop :=
  ∀ j < 16, p384Represents (gpt X (j + 1 : Nat)) (tripleNat6 ((t.val.drop (18 * j)).take 18))

local instance : Inhabited JacobianMontPoint := ⟨⟨Array.repeat 18#usize 0#u64⟩⟩

private def Rows (X : p384Curve.Point) (a : Points) (n : Nat) : Prop :=
  ∀ j < n, jrep (gpt X (j + 1 : Nat)) a.val[j]!

variable {X : p384Curve.Point} {p q : JacobianMontPoint} {n : Nat}

private theorem read {a : Points} (ha : Rows X a n) (j : Usize) (hj : j.val < n) (hn : n ≤ 16) :
    Array.index_usize a j ⦃ r => jrep (gpt X (j.val + 1 : Nat)) r ⦄ := by
  step with Std.Array.index_usize_spec a j (by simp; omega) as ⟨r, hr⟩
  rw [hr, ← getElem!_pos]
  exact ha _ hj

private theorem put {a : Points} (ha : Rows X a n) (i : Usize) (hi : i.val = n) (hn : n < 16)
    (hp : jrep (gpt X (n + 1 : Nat)) p) :
    Array.update a i p ⦃ r => Rows X r (n + 1) ⦄ := by
  step with Std.Array.update_spec a i p (by simp; omega) as ⟨r, hr⟩
  intro j hj
  rw [hr, Std.Array.set_val_eq, getElem!_pos _ j (by simp; omega), List.getElem_set, hi]
  split
  · subst j; exact hp
  · rw [← getElem!_pos]; exact ha _ (by omega)

private theorem twice (hp : jrep (gpt X (n : Int)) p) :
    JacobianMontPoint.double p ⦃ r => jrep (gpt X ((n + n : Nat) : Int)) r ⦄ := by
  unfold JacobianMontPoint.double JacobianMontPoint.zero
  simp only [bind_ok]
  step with nist.P384.p384_montjdouble_spec _ p.xyz hp as ⟨b, hb⟩
  rw [gpt, Nat.cast_add, add_zsmul, ← nist.fromM_add]
  exact hb

private theorem plus_one (hX : addOrderOf X = n384)
    (hp : jrep (gpt X 1) p) (hq : jrep (gpt X (n : Int)) q) (hn : 1 < n ∧ n < 16) :
    JacobianMontPoint.add p q ⦃ r => jrep (gpt X ((n + 1 : Nat) : Int)) r ⦄ := by
  unfold JacobianMontPoint.add
  step as ⟨inf, _⟩
  step with nist.P384.p384_montjadd_spec inf.xyz p.xyz q.xyz hp hq as ⟨b, hb⟩
  rw [gpt, Nat.cast_add, Nat.cast_one, add_comm, add_zsmul, ← nist.fromM_add]
  apply hb
  exact fun h => (gpt_ne X hX _ _ (by unfold Int.ModEq n384; omega) h).elim

private theorem pack {a : Points} (it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter JacobianMontPoint))
    (ha : Rows X a 16) (ht : it.iter.slice.val = a.val) (hi : it.iter.i = it.count.val) (hk : it.count.val = 0) :
    AffineMontPoint.public_precomp_w5_loop it (Array.repeat 288#usize 0#u64) ⦃ r => TabulatedW5 X r ⦄ := by
  unfold AffineMontPoint.public_precomp_w5_loop
  apply loop.spec_decr_nat (fun q => 16 - q.1.count.val)
    (fun q => q.1.iter.slice.val = a.val ∧ q.1.iter.i = q.1.count.val ∧ q.1.count.val ≤ 16 ∧
      ∀ j < q.1.count.val, (q.2.val.drop (18 * j)).take 18 = a.val[j]!.xyz.val)
  · rintro ⟨it, t⟩ ⟨ht, hi, hk, hr⟩
    simp only at ht hi hk hr ⊢
    unfold AffineMontPoint.public_precomp_w5_loop.body
    simp only [core.iter.adapters.enumerate.IteratorEnumerate.next, core.slice.iter.IteratorSliceIter.next]
    have hsl : it.iter.slice.len.val = 16 := by simp [Slice.len, ht]
    split
    · rename_i hlt
      have h16 : it.count.val < 16 := by omega
      have he : it.iter.slice[it.iter.i] = a.val[it.count.val]! := by
        show it.iter.slice.val[it.iter.i]'(by simp [Slice.len] at hlt; omega) = _
        rw [← getElem!_pos, ht, hi]
      step as ⟨i, hi'⟩
      step as ⟨u, hu⟩
      step as ⟨v, hv⟩
      step as ⟨w, hw⟩
      step as ⟨s, back, hs, hl, hb⟩
      simp only [lift, bind_ok]
      step as ⟨r, hr'⟩
      · simp [hl]; omega
      refine ⟨ht, by omega, by omega, ?_, by omega⟩
      intro j hj
      rw [hb, hr', Array.val_to_slice, hu, he]
      have ha18 : a.val[it.count.val]!.xyz.val.length = 18 := (a.val[it.count.val]!.xyz).property
      have ht288 : t.val.length = 288 := t.property
      apply List.ext_getElem (by simp; omega)
      intro k h₁ h₂
      rw [List.getElem_take, List.getElem_drop, ← getElem!_pos]
      by_cases hj' : j = it.count.val
      · subst j
        rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by omega⟩,
          Nat.add_sub_cancel_left, getElem!_pos]
      · have hk18 : k < 18 := by simpa using h₂
        rw [List.getElem!_setSlice!_prefix _ _ _ _ (by omega)]
        have h := hr j (by omega)
        have hk' : k < ((t.val.drop (18 * j)).take 18).length := by rw [h]; exact h₂
        rw [← getElem!_pos _ k, ← h, getElem!_pos _ k hk', List.getElem_take,
          List.getElem_drop, ← getElem!_pos]
    · rename_i hlt
      simp [WP.spec_ok]
      intro j hj
      rw [hr j (by omega)]
      exact ha _ hj
  · exact ⟨ht, hi, by simp [hk], by simp [hk]⟩

private theorem pred_eq (i j : Usize) (h : i.val = j.val + 1) : i - 1#usize = ok j := by
  change UScalar.sub i 1#usize = _
  simp only [UScalar.sub, h, show (1#usize).val = 1 from rfl,
    Nat.not_lt_of_ge (Nat.le_add_left 1 _), ↓reduceIte, Nat.add_sub_cancel]
  apply congrArg ok
  apply UScalar.eq_of_val_eq
  simp only [UScalar.val, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt j.hBounds

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
/-- Check the unrolled doubling and addition chain against the same
row numbering as the scan. -/
theorem precomp_spec (hX : addOrderOf X = n384) (pt : AffineMontPoint)
    (hp : p384Represents2 (nist.fromM X) (pairNat6 pt.xy.val)) :
    AffineMontPoint.public_precomp_w5 pt ⦃ t => TabulatedW5 X t ⦄ := by
  unfold AffineMontPoint.public_precomp_w5 JacobianMontPoint.zero
  simp only [bind_ok, lift, core.slice.Slice.iter,
    pred_eq 1#usize 0#usize rfl,
    pred_eq 2#usize 1#usize rfl,
    pred_eq 3#usize 2#usize rfl,
    pred_eq 4#usize 3#usize rfl,
    pred_eq 5#usize 4#usize rfl,
    pred_eq 6#usize 5#usize rfl,
    pred_eq 7#usize 6#usize rfl,
    pred_eq 8#usize 7#usize rfl,
    pred_eq 9#usize 8#usize rfl,
    pred_eq 10#usize 9#usize rfl,
    pred_eq 11#usize 10#usize rfl,
    pred_eq 12#usize 11#usize rfl,
    pred_eq 13#usize 12#usize rfl,
    pred_eq 14#usize 13#usize rfl,
    pred_eq 15#usize 14#usize rfl,
    pred_eq 16#usize 15#usize rfl]
  step with from_affine_spec pt as ⟨p, hp'⟩
  have h1 : jrep (gpt X (1 : Nat)) p := by
    rw [jrep, hp', CURVE_ONE_MONT_val, gpt, Nat.cast_one, one_zsmul]
    exact represents_of_represents2 _ _ _ hp
  have h0 : Rows X (Array.repeat 16#usize ⟨Array.repeat 18#usize 0#u64⟩) 0 :=
    fun _ h => False.elim (Nat.not_lt_zero _ h)
  step with put h0 0#usize rfl (by decide) h1 as ⟨_, t1⟩
  step with read t1 0#usize (by decide) (by decide) as ⟨_, hx⟩
  step with twice hx as ⟨_, h2⟩
  step with put t1 1#usize rfl (by decide) h2 as ⟨_, t2⟩
  step with read t2 0#usize (by decide) (by decide) as ⟨_, hbase⟩
  step with read t2 1#usize (by decide) (by decide) as ⟨_, hx⟩
  step with plus_one hX hbase hx (by decide) as ⟨_, h3⟩
  step with put t2 2#usize rfl (by decide) h3 as ⟨_, t3⟩
  step with read t3 1#usize (by decide) (by decide) as ⟨_, hx⟩
  step with twice hx as ⟨_, h4⟩
  step with put t3 3#usize rfl (by decide) h4 as ⟨_, t4⟩
  step with read t4 0#usize (by decide) (by decide) as ⟨_, hbase⟩
  step with read t4 3#usize (by decide) (by decide) as ⟨_, hx⟩
  step with plus_one hX hbase hx (by decide) as ⟨_, h5⟩
  step with put t4 4#usize rfl (by decide) h5 as ⟨_, t5⟩
  step with read t5 2#usize (by decide) (by decide) as ⟨_, hx⟩
  step with twice hx as ⟨_, h6⟩
  step with put t5 5#usize rfl (by decide) h6 as ⟨_, t6⟩
  step with read t6 0#usize (by decide) (by decide) as ⟨_, hbase⟩
  step with read t6 5#usize (by decide) (by decide) as ⟨_, hx⟩
  step with plus_one hX hbase hx (by decide) as ⟨_, h7⟩
  step with put t6 6#usize rfl (by decide) h7 as ⟨_, t7⟩
  step with read t7 3#usize (by decide) (by decide) as ⟨_, hx⟩
  step with twice hx as ⟨_, h8⟩
  step with put t7 7#usize rfl (by decide) h8 as ⟨_, t8⟩
  step with read t8 0#usize (by decide) (by decide) as ⟨_, hbase⟩
  step with read t8 7#usize (by decide) (by decide) as ⟨_, hx⟩
  step with plus_one hX hbase hx (by decide) as ⟨_, h9⟩
  step with put t8 8#usize rfl (by decide) h9 as ⟨_, t9⟩
  step with read t9 4#usize (by decide) (by decide) as ⟨_, hx⟩
  step with twice hx as ⟨_, h10⟩
  step with put t9 9#usize rfl (by decide) h10 as ⟨_, t10⟩
  step with read t10 0#usize (by decide) (by decide) as ⟨_, hbase⟩
  step with read t10 9#usize (by decide) (by decide) as ⟨_, hx⟩
  step with plus_one hX hbase hx (by decide) as ⟨_, h11⟩
  step with put t10 10#usize rfl (by decide) h11 as ⟨_, t11⟩
  step with read t11 5#usize (by decide) (by decide) as ⟨_, hx⟩
  step with twice hx as ⟨_, h12⟩
  step with put t11 11#usize rfl (by decide) h12 as ⟨_, t12⟩
  step with read t12 0#usize (by decide) (by decide) as ⟨_, hbase⟩
  step with read t12 11#usize (by decide) (by decide) as ⟨_, hx⟩
  step with plus_one hX hbase hx (by decide) as ⟨_, h13⟩
  step with put t12 12#usize rfl (by decide) h13 as ⟨_, t13⟩
  step with read t13 6#usize (by decide) (by decide) as ⟨_, hx⟩
  step with twice hx as ⟨_, h14⟩
  step with put t13 13#usize rfl (by decide) h14 as ⟨_, t14⟩
  step with read t14 0#usize (by decide) (by decide) as ⟨_, hbase⟩
  step with read t14 13#usize (by decide) (by decide) as ⟨_, hx⟩
  step with plus_one hX hbase hx (by decide) as ⟨_, h15⟩
  step with put t14 14#usize rfl (by decide) h15 as ⟨_, t15⟩
  step with read t15 7#usize (by decide) (by decide) as ⟨_, hx⟩
  step with twice hx as ⟨_, h16⟩
  step with put t15 15#usize rfl (by decide) h16 as ⟨_, t16⟩
  step as ⟨it, hi, hj⟩
  exact pack it t16 (by simp [hi]) (by simp [hi, hj]) (by simp [hj])

end rind.armv7.P384
