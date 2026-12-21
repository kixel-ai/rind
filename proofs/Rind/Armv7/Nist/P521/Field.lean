module
public import Rind.Armv7.Nist.P521.Fiat
public import Rind.P521Group
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-! The Solinas operations produce tight elements either directly or after
one carry. Every use of a loose input passes through one of these contracts. -/

namespace rind.armv7.nist.P521
open low.generic.limb32

/-- Representation of a residue inside the point formulas. -/
structure Encoded (x : Fe521) (a : ZMod p521) : Prop where
  bound : Tight x
  val : value x = a

variable {x y : Fe521} {a b : ZMod p521}

theorem fe_limbs : p521.FE_LIMBS = 19#usize := by unfold p521.FE_LIMBS; rfl

private theorem relax (hx : Encoded x a) :
    p521.relax x ⦃ r => Loose r ∧ value r = a ⦄ := by
  unfold p521.relax
  rw [← hx.val]
  exact fiat_p521_relax_spec _ x hx.bound

private theorem carry (hx : Loose x) :
    p521.carry x ⦃ r => Encoded r (value x) ⦄ := by
  unfold p521.carry
  exact WP.spec_mono (fiat_p521_carry_spec _ x hx) fun _ h => ⟨h.1, h.2⟩

theorem fe_mul (hx : Encoded x a) (hy : Encoded y b) :
    p521.fe_mul x y ⦃ r => Encoded r (a * b) ⦄ := by
  unfold p521.fe_mul
  step with relax hx as ⟨u, hu, eu⟩
  step with relax hy as ⟨v, hv, ev⟩
  rw [← eu, ← ev]
  exact WP.spec_mono (fiat_p521_carry_mul_spec _ u v hu hv) fun _ h => ⟨h.1, h.2⟩

theorem fe_sqr (hx : Encoded x a) :
    p521.fe_sqr x ⦃ r => Encoded r (a ^ 2) ⦄ := by
  unfold p521.fe_sqr
  step with relax hx as ⟨u, hu, eu⟩
  rw [← eu]
  exact WP.spec_mono (fiat_p521_carry_square_spec _ u hu) fun _ h => ⟨h.1, h.2⟩

theorem fe_add (hx : Encoded x a) (hy : Encoded y b) :
    p521.fe_add x y ⦃ r => Encoded r (a + b) ⦄ := by
  unfold p521.fe_add
  step with fiat_p521_add_spec _ x y hx.bound hy.bound as ⟨t, ht, et⟩
  rw [← hx.val, ← hy.val, ← et]
  exact carry ht

theorem fe_double (hx : Encoded x a) :
    p521.fe_double x ⦃ r => Encoded r (2 * a) ⦄ := by
  rw [two_mul]
  exact fe_add hx hx

theorem fe_sub (hx : Encoded x a) (hy : Encoded y b) :
    p521.fe_sub x y ⦃ r => Encoded r (a - b) ⦄ := by
  unfold p521.fe_sub
  step with fiat_p521_sub_spec _ x y hx.bound hy.bound as ⟨t, ht, et⟩
  rw [← hx.val, ← hy.val, ← et]
  exact carry ht

theorem fe_opp (hx : Encoded x a) :
    p521.fe_opp x ⦃ r => Encoded r (-a) ⦄ := by
  unfold p521.fe_opp
  step with fiat_p521_opp_spec _ x hx.bound as ⟨t, ht, et⟩
  rw [← hx.val, ← et]
  exact carry ht

theorem select_spec (flag : U8) (x y : Fe521) (hf : flag.val ≤ 1) :
    p521.select flag x y ⦃ r => r = if flag.val = 0 then x else y ⦄ := by
  unfold p521.select
  step with fiat_p521_selectznz_spec _ flag x y hf as ⟨r, hr⟩
  exact hr

end rind.armv7.nist.P521
