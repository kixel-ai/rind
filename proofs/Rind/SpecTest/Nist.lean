module
public import Rind.P256Group
public import Rind.P384Group
@[expose] public section

/-!
# The NIST curves' group law, computed

`nist.inv` picks the inverse by `Classical.choose`, and `nist.pow` adds a point
once per unit of the scalar, so neither runs on a real key. `invC`, `addC`,
and `powC` compute them, by ZMod's inverse and by doubling and adding, and the
theorems below prove each equal to its spec on the inputs the proofs pass it:
a prime field, and a point on the curve. `ecdsaSignC` and `ecdsaVerifiesC`
are FIPS 186-5's ECDSA over them, proven equal to `nist.ecdsaSign` and
`nist.ecdsaVerifies`. The spec tests (`Rind.SpecTest.Server`) run these.
-/

namespace rind.spec.nist

theorem coeff_eq (r : Nat) (s t : Int) (r' : Nat) (s' t' : Int) :
    coeff r s r' s' = (Nat.xgcdAux r s t r' s' t').2.1 := by
  rw [coeff]
  split
  · subst r; simp
  · rw [Nat.xgcdAux_rec (by omega)]
    exact coeff_eq _ _ _ _ _ _
termination_by r
decreasing_by exact Nat.mod_lt _ (by omega)

theorem invMod_eq (n a : Nat) : invMod n a = ((a : ZMod n)⁻¹).val := by
  cases n with
  | zero => rfl
  | succ n =>
    change _ = ((Nat.gcdA (a : ZMod (n+1)).val (n+1) : ZMod (n+1))).val
    rw [ZMod.val_natCast, invMod, ite_eq_right (by omega), coeff_eq _ _ 0 _ _ 1,
      ← ZMod.val_intCast, Int.toNat_natCast]
    rfl

theorem mulInv_eq (n x a : Nat) : mulInv n x a = ((x : ZMod n) * (a : ZMod n)⁻¹).val := by
  rw [mulInv, invMod_eq, ZMod.val_mul, ZMod.val_natCast]

theorem invC_eq (p a : Nat) : invC p a = if a < p then ((a : ZMod p)⁻¹).val else 0 := by
  rw [invC, invMod_eq]

variable {p : Nat} [Fact p.Prime]

theorem inv_eq_invC (a : Nat) : inv p a = invC p a := by
  rw [invC_eq]
  split_ifs with h
  · have := inv_val (p := p) (a : ZMod p)
    rwa [ZMod.val_natCast_of_lt h] at this
  · unfold inv
    split_ifs with h'
    · exact absurd h'.1 h
    · rfl

theorem add_eq_addC (P Q : Point) : add p P Q = addC p P Q := by
  have h : inv p = invC p := funext inv_eq_invC
  cases P <;> cases Q <;> simp only [add, addC, h]

variable [Fact (3 < p)] {b : Nat}

theorem powC_fromM (X : (curve p b).Point) (n : Nat) : powC p (fromM X) n = fromM (n • X) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [powC]
    split_ifs with h0 h2
    · subst h0; simp [fromM]
    · simp only []
      rw [ih (n / 2) (by omega), ← add_eq_addC, fromM_add, ← add_nsmul]
      congr 2; omega
    · simp only []
      rw [ih (n / 2) (by omega)]
      simp only [← add_eq_addC, fromM_add]
      rw [← add_nsmul, ← succ_nsmul']
      congr 2; omega

/-- `powC` is `pow` on a point of the curve. -/
theorem pow_eq_powC (hb2 : (b + 2) % p ≠ 0) (hb2' : (b + (p - 2)) % p ≠ 0) {P : Point}
    (hP : OnCurve p b P) (n : Nat) : pow p P n = powC p P n := by
  obtain ⟨X, rfl⟩ : ∃ X : (curve p b).Point, fromM X = P := by
    match P, hP with
    | none, _ => exact ⟨0, rfl⟩
    | some (x, y), h => exact fromM_of_onCurve hb2 hb2' h
  rw [pow_fromM, powC_fromM]

theorem ecdsaSign_eq_ecdsaSignC (hb2 : (b + 2) % p ≠ 0) (hb2' : (b + (p - 2)) % p ≠ 0) {G : Point}
    (hG : OnCurve p b G) (n d k e : Nat) : ecdsaSign p n G d k e = ecdsaSignC p n G d k e := by
  rw [ecdsaSign, ecdsaSignC, pow_eq_powC hb2 hb2' hG]
  simp only [mulInv_eq]
  rcases powC p G k with _ | ⟨x, y⟩ <;> rfl

theorem ecdsaVerifies_iff (hb2 : (b + 2) % p ≠ 0) (hb2' : (b + (p - 2)) % p ≠ 0) {G Q : Point}
    (hG : OnCurve p b G) (hQ : OnCurve p b Q) (n e r s : Nat) :
    ecdsaVerifies p n G Q e r s ↔ ecdsaVerifiesC p n G Q e r s = true := by
  rw [ecdsaVerifies, ecdsaVerifiesC, pow_eq_powC hb2 hb2' hG, pow_eq_powC hb2 hb2' hQ, add_eq_addC]
  simp only [mulInv_eq, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4, h⟩
    refine ⟨⟨h1, h2, h3, h4⟩, ?_⟩
    split at h <;> simp_all
  · rintro ⟨⟨h1, h2, h3, h4⟩, h⟩
    refine ⟨h1, h2, h3, h4, ?_⟩
    split at h <;> simp_all

end rind.spec.nist
