module
public import Rind.Armv7.Nist.P521.Bits
public import Rind.Armv7.Nist.P521.Field
public import Rind.Armv7.Nist.P521.Pack
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-! The Rust field decoder cuts at the offsets used by the Solinas
evaluation. Every resulting digit is strictly below its radix. -/

namespace rind.armv7.nist.P521
open low.generic.limb32
set_option exponentiation.threshold 768

theorem offset_spec (i : Usize) (hi : i.val ≤ 19) :
    p521.offset i ⦃ r => r.val = offset i.val ⦄ := by
  unfold p521.offset
  step as ⟨j, hj⟩
  simp [core.num.Usize.div_ceil, fe_limbs, offset, hj]

theorem shift32 (w : Usize) (hw : w.val = 27 ∨ w.val = 28) :
    1#u32 <<< w ⦃ r => r.val = 2 ^ w.val ⦄ := by
  step as ⟨a, ha, _⟩
  · omega
  rw [ha, Nat.shiftLeft_eq, show U32.size = 2 ^ 32 by simp [U32.size, U32.numBits]]
  rcases hw with h | h <;> rw [h] <;> decide

private theorem shift64 (w : Usize) (hw : w.val = 27 ∨ w.val = 28) :
    1#u64 <<< w ⦃ r => r.val = 2 ^ w.val ⦄ := by
  step as ⟨a, ha, _⟩
  · omega
  rw [ha, Nat.shiftLeft_eq, show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits]]
  rcases hw with h | h <;> rw [h] <;> decide

private theorem cut (x : Words) :
    p521.fe x ⦃ r => ∀ i < 19, r.val[i]!.val = wordsNat x.val / 2 ^ offset i % radix i ⦄ := by
  unfold p521.fe
  apply WP.spec_bind (rind.from_fn_spec 19#usize 19 rfl
    p521.fe.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32 x
    (fun k v => v.val = wordsNat x.val / 2 ^ offset k % radix k) ?_)
  · intro a ha; exact (WP.spec_ok _).mpr ha
  intro i hi
  simp only [p521.fe.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut]
  step with offset_spec i (by omega) as ⟨start, hs⟩
  step as ⟨j, hj⟩
  step with offset_spec j (by omega) as ⟨stop, he⟩
  rw [hj] at he
  have h := width i.val
  have ho : offset i.val ≤ 494 := by unfold offset; omega
  step as ⟨w, hw⟩
  · omega
  step as ⟨k, hk⟩
  step as ⟨s, hshift⟩
  step as ⟨b, hb⟩
  step as ⟨lo, hlo, _⟩
  step as ⟨last, hl⟩
  have hw' : w.val = offset (i.val + 1) - offset i.val := by omega
  have hk' : k.val = offset i.val / 64 := by omega
  have hs' : s.val = offset i.val % 64 := by omega
  have hlow : lo.val = x.val[k.val]!.val >>> s.val := by
    rw [hlo, hb, ← getElem!_pos]
  apply WP.spec_bind (Pₘ := fun v : U64 => v.val % radix i.val =
    wordsNat x.val / 2 ^ offset i.val % radix i.val)
  · have hd := read_digit x.val x.property i.val hi
    dsimp only at hd
    rw [← hk', ← hs', ← hw', ← hlow] at hd
    split
    · rename_i hlt
      change 64 < last.val at hlt
      step as ⟨k', hk''⟩
      step as ⟨b', hb'⟩
      step as ⟨s', hs''⟩
      step as ⟨v, hv, _⟩
      · omega
      rw [UScalar.val_or, hv, show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits], hb', ← getElem!_pos, hk'', hs'']
      rw [ite_eq_left (by omega)] at hd
      exact hd
    · rename_i hlt
      change ¬ 64 < last.val at hlt
      rw [ite_eq_right (by omega)] at hd
      exact (WP.spec_ok _).mpr hd
  · intro v hv
    step with shift64 w (by omega) as ⟨m, hm'⟩
    have hpos : 0 < m.val := by rw [hm']; exact Nat.two_pow_pos _
    step as ⟨mask, hm⟩
    rw [hm'] at hm
    simp only [lift, bind_ok, WP.spec_ok, true_and]
    rw [UScalar.cast_val_eq, UScalarTy.numBits, UScalar.val_and, hm, Nat.and_two_pow_sub_one_eq_mod,
      hw', ← radix, hv, Nat.mod_eq_of_lt]
    exact (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))

theorem fe_spec (x : Words) :
    p521.fe x ⦃ r => Encoded r ((wordsNat x.val % 2 ^ 521 : Nat) : ZMod p521) ⦄ := by
  apply WP.spec_mono (cut x)
  intro r hr
  constructor
  · intro i hi
    rw [hr i hi]
    exact (Nat.mod_lt _ (Nat.two_pow_pos _)).le
  · exact congrArg Nat.cast (digits_cut _ _ hr)

theorem fe_bounded (x : Words) (hx : wordsNat x.val < 2 ^ 521) :
    p521.fe x ⦃ r => Encoded r (wordsNat x.val) ⦄ := by
  simpa only [Nat.mod_eq_of_lt hx] using fe_spec x

end rind.armv7.nist.P521
