module
public import Rind.Exec.Montgomery
public import Rind.SpecTest.Nist
public import Rind.X25519Ladder
@[expose] public section

/-! The executable ladder is the reference ladder on arbitrary
projective states, including the zero denominator case at the final swap. -/

namespace rind.spec

private theorem affine_eq {p : Nat} [NeZero p] (x z : ZMod p) :
    nist.mulInv p x.val z.val = (x * z⁻¹).val := by
  simp only [nist.mulInv_eq, ZMod.natCast_val, ZMod.cast_id', id_eq]

open montgomery in
private theorem ladder25519_eq (a u : ZMod p25519) (k t : Nat)
    (x z y w : ZMod p25519) (swap : Bool) :
    ladderC a u k t x z y w swap =
      let s := XZ.ladderLoop a u k t ⟨⟨x, z⟩, ⟨y, w⟩, swap⟩
      let P := (XZ.cswap s.swap s.R₀ s.R₁).1
      (P.U, P.W) := by
  induction t generalizing x z y w swap with
  | zero => cases swap <;> rfl
  | succ t ih =>
    rw [ladderC, XZ.ladderLoop]
    cases h : swap ^^ k.testBit t <;>
      simp only [XZ.ladderStep, XZ.cswap, XZ.dbl, XZ.add, h, Bool.false_eq_true,
        ↓reduceIte, pow_two] <;> apply ih

open montgomery in
theorem rfcx25519C_eq (k u : Nat) : rfcx25519C k u = rfcx25519 k u := by
  let v : ZMod p25519 := ↑(u % 2 ^ 255 : Nat)
  have eq (t : Nat) :
      let r := ladderC 121665 v (clamp k) t 1 0 v 1 false
      nist.mulInv p25519 r.1.val r.2.val =
        (XZ.ladder 121665 t (clamp k) v).val := by
    dsimp only
    rw [affine_eq, ladder25519_eq, XZ.ladder, XZ.toU, div_eq_mul_inv]
    rfl
  rw [rfcx25519_eq_ladder]
  exact eq 255

end rind.spec
