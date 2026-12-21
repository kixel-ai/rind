module
public import Rind.Armv7.Nist.Ranges
public import Rind.Nist
public import Mathlib.Algebra.Field.ZMod
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow

namespace rind.armv7.nist

/-- Field and scalar inversion use the same repeated-squaring loop. -/
theorem squares {α : Type} {m : Nat} (Encoded : α → ZMod m → Prop) (s : α → Result α)
    (hs : ∀ {x : α} {a : ZMod m}, Encoded x a → s x ⦃ r => Encoded r (a ^ 2) ⦄)
    {x : α} {a : ZMod m} (hx : Encoded x a) (n : Usize) :
    loop (fun (it, r) => do
      let (o, it') ← core.iter.range.IteratorRange.next core.iter.range.StepUsize it
      match o with
      | none => ok (done r)
      | some _ => do
        let r' ← s r
        ok (cont (it', r')))
      (⟨0#usize, n⟩, x) ⦃ r => Encoded r (a ^ (2 ^ n.val : Nat)) ⦄ := by
  apply loop.spec_decr_nat (fun q => n.val - q.1.start.val)
    (fun q => q.1.end.val = n.val ∧ q.1.start.val ≤ n.val ∧ Encoded q.2 (a ^ (2 ^ q.1.start.val : Nat)))
  · rintro ⟨it, r⟩ ⟨he, hb, hr⟩
    simp only at he hb hr ⊢
    step as ⟨o, it', ho, he'⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      simp only
      step with hs hr as ⟨r', hr'⟩
      refine ⟨by rw [he', he], by omega, ?_, by omega⟩
      rw [hst, pow_succ, pow_mul]
      exact hr'
    · obtain ⟨rfl, -⟩ := ho
      rw [show it.start.val = n.val by omega] at hr
      exact (WP.spec_ok _).mpr hr
  · simp [hx]

theorem inverse_spec {m : Nat} [Fact m.Prime] (x : Nat) :
    let r := ((x : ZMod m)⁻¹).val
    r < m ∧ (x % m = 0 → r = 0) ∧ (x % m ≠ 0 → x * r % m = 1) := by
  dsimp
  refine ⟨ZMod.val_lt _, ?_, ?_⟩
  · intro hx
    have h : (x : ZMod m) = 0 := by rwa [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
    simp [h]
  · intro hx
    have h : (x : ZMod m) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
    rw [← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_zmod_val, mul_inv_cancel₀ h, ZMod.val_one]

end rind.armv7.nist
