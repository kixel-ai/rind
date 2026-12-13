module
public import Rind.Armv7.CtEqual
public import Rind.Armv7.Nist.Funs
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-! SEC 1 decompression uses the generic selector shared by the NIST
curves. The same top bit as in `ct::is_zero` is negated to a whole mask. -/

namespace rind.armv7.nist
open low.generic.limb32

private theorem mask_spec (p : U64) :
    p384.mask_nonzero p ⦃ m => m = if p.val ≠ 0 then ~~~ 0#u64 else 0#u64 ⦄ := by
  simp only [p384.mask_nonzero, core.num.U64.wrapping_neg, low.ct.opaque,
    U64.Insts.RindLowCtOpaque.opaque, low.ct.opaque_u64, lift, bind_ok]
  step as ⟨i, _, hi⟩
  have h : i.bv = if p.val = 0 then 0#64 else 1#64 := by
    refine hi.trans ?_
    have he := congrArg (· ^^^ 1#64) (is_zero_bv p.bv)
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] at he
    have hx : p.bv = 0#64 ↔ p.val = 0 := by rw [BitVec.toNat_eq, UScalar.bv_toNat, BitVec.toNat_zero]
    simp only [hx] at he
    split_ifs at he ⊢ <;> exact he
  apply UScalar.eq_of_val_eq
  change (-i.bv).toNat = _
  rw [h]
  split_ifs <;> first | rfl | contradiction

private theorem select (p x y : U64) :
    let m := if p.val ≠ 0 then ~~~ 0#u64 else 0#u64
    (x &&& m) ||| (y &&& ~~~m) = if p.val ≠ 0 then x else y := by
  dsimp only
  apply UScalar.eq_of_val_eq
  rw [← UScalar.bv_toNat, ← UScalar.bv_toNat]
  split <;> simp [UScalar.bv_and]

theorem bignum_mux_spec (p : U64) (z x y : Slice U64) (hx : x.length = z.length)
    (hy : y.length = z.length) :
    p384.bignum_mux p z x y ⦃ r =>
      r.length = z.length ∧ wordsNat r.val = if p.val ≠ 0 then wordsNat x.val else wordsNat y.val ⦄ := by
  unfold p384.bignum_mux
  step with mask_spec p as ⟨m, hm⟩
  simp only [lift, bind_ok, p384.bignum_mux_loop]
  let src := if p.val ≠ 0 then x else y
  have hl : src.length = z.length := by unfold src; split <;> assumption
  apply loop.spec_decr_nat (fun q => z.length - q.1.start.val)
    (fun q => q.1.end.val = z.length ∧ q.1.start.val ≤ z.length ∧ q.2.length = z.length ∧
      ∀ j < q.1.start.val, q.2.val[j]! = src.val[j]!)
  · rintro ⟨it, r⟩ ⟨he, hu, hr, hd⟩
    simp only at he hu hr hd ⊢
    unfold p384.bignum_mux_loop.body
    step as ⟨o, it', ho, he'⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hs⟩ := ho
      simp only
      step as ⟨a, ha⟩
      simp only [lift, bind_ok]
      step as ⟨b, hb⟩
      step as ⟨s, hs'⟩
      refine ⟨by rw [he', he], by omega, by simp [hs', hr], ?_, by omega⟩
      intro j hj
      have hv : j < r.val.length := by change j < r.length; omega
      rw [hs', Slice.set_val_eq, getElem!_pos _ j (by simpa using hv), List.getElem_set]
      split
      · subst j
        rw [hm, select, ha, hb, ← getElem!_pos, ← getElem!_pos]
        unfold src
        split <;> rfl
      · rw [← getElem!_pos]; exact hd _ (by omega)
    · obtain ⟨rfl, -⟩ := ho
      refine (WP.spec_ok _).mpr ⟨hr, ?_⟩
      have heq : r.val = src.val := by
        apply List.ext_getElem (hr.trans hl.symm)
        intro j hj hj'
        change j < r.length at hj
        rw [← getElem!_pos, ← getElem!_pos, hd _ (by omega)]
      rw [heq]
      unfold src
      split <;> rfl
  · simp [core.cmp.impls.OrdUsize.min_val, hx, hy]

end rind.armv7.nist
