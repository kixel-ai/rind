module
public import Rind.X86_64.Nist.Funs
public import Rind.Nist
public import Rind.LimbArray
public import Rind.X86_64.P256Mont
public import Rind.X86_64.P384Keygen
public import Rind.P256Group
public import Rind.P384Group
public import Rind.P521Group
import Mathlib.Tactic.LinearCombination
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.x86_64.nist

/-!
# NIST field elements as values of `ZMod p`

`P256.Swu.repr`, `P384.Swu.repr`, and `P521.Swu.repr` name the limb array that
holds a field element: its Montgomery form on P-256 and P-384, and the reduced
value itself on P-521. The theorems below state each curve's field
operations on those representatives, for the point decompression proofs in
`Rind.X86_64.P256Decompress`, `Rind.X86_64.P384Decompress`, and
`Rind.X86_64.EcdsaPublicKey`, and P-521's point proofs in
`Rind.X86_64.P521Msm`. `admin/prove` writes the aarch64 copy by renaming the
target.
-/

set_option exponentiation.threshold 576

namespace rind.x86_64

namespace P384.Swu

abbrev R : ZMod p384 := 2 ^ 384
abbrev repr (a : ZMod p384) : mid.p384.FieldElement := swuMont 6#usize R a

@[simp] theorem value (a : ZMod p384) : wordsNat (repr a).val = (a * R).val :=
  limbArray_value (lt_trans (ZMod.val_lt _) p384_lt)

private theorem inverse : R * (p384RInv : ZMod p384) = 1 := by decide +kernel

theorem mul (h : Runs) (a b : ZMod p384) :
    mid.p384.FieldElement.mont_mul (repr a) (repr b) = ok (repr (a * b)) := by
  apply result_limbArray
  apply WP.spec_mono (mont_mul_spec h _ _ (by simpa [feNat] using (a * R).val_lt)
    (by simpa [feNat] using (b * R).val_lt))
  intro x hx
  simpa only [feNat, value, mont_mul_value R _ inverse] using hx

theorem sqr (h : Runs) (a : ZMod p384) :
    mid.p384.FieldElement.mont_sqr (repr a) = ok (repr (a ^ 2)) := by
  apply result_limbArray
  apply WP.spec_mono (mont_sqr_spec h _ (by simpa [feNat] using (a * R).val_lt))
  intro x hx
  simpa only [feNat, value, pow_two, ← mul_assoc, mont_mul_value R _ inverse] using hx

theorem sqr_n (h : Runs) (a : ZMod p384) (n : Usize) :
    mid.p384.FieldElement.mont_sqr_n (repr a) n = ok (repr (a ^ (2 ^ n.val))) :=
  square_loop repr mid.p384.FieldElement.mont_sqr (sqr h) a n

theorem add (a b : ZMod p384) :
    mid.p384.FieldElement.add (repr a) (repr b) = ok (repr (a + b)) := by
  apply result_limbArray
  apply WP.spec_mono (fe_add_spec _ _ (by simpa [feNat] using (a * R).val_lt)
    (by simpa [feNat] using (b * R).val_lt))
  intro x hx
  simpa only [feNat, value, mont_add_value] using hx

theorem neg (a : ZMod p384) :
    mid.p384.FieldElement.negate_mod_p (repr a) = ok (repr (-a)) := by
  apply result_limbArray
  unfold mid.p384.FieldElement.negate_mod_p mid.p384.FieldElement.Insts.CoreDefaultDefault.default
    core.default.DefaultArray.default
  step as ⟨r, hr⟩
  simp only [value] at hr
  have hlt := (a * R).val_lt
  simpa only [neg_mul, ZMod.neg_val'] using hr (by omega)

theorem demont (h : Runs) (a : ZMod p384) :
    mid.p384.FieldElement.demont (repr a) = ok (limbArray 6#usize a.val) := by
  apply result_limbArray
  apply WP.spec_mono (demont_spec h _ (by simpa [feNat] using (a * R).val_lt))
  intro y hy
  simpa only [feNat, value, mont_demont_value R a _ inverse] using hy

end P384.Swu

-- BEGIN P521
namespace P521.Swu

abbrev repr (a : ZMod p521) : mid.p521.FieldElement := limbArray 9#usize a.val

@[simp] theorem value (a : ZMod p521) : wordsNat (repr a).val = a.val :=
  limbArray_value (lt_trans a.val_lt (by decide +kernel : p521 < 2 ^ (64 * (9#usize).val)))

theorem mul (h : Runs) (a b : ZMod p521) :
    mid.p521.FieldElement.mul (repr a) (repr b) = ok (repr (a * b)) := by
  apply result_limbArray
  unfold mid.p521.FieldElement.mul mid.p521.FieldElement.Insts.CoreDefaultDefault.default
    core.default.DefaultArray.default
  step as ⟨r, hr⟩
  simp only [value] at hr
  simpa only [ZMod.val_mul] using hr a.val_lt b.val_lt

theorem sqr (h : Runs) (a : ZMod p521) :
    mid.p521.FieldElement.sqr (repr a) = ok (repr (a ^ 2)) := by
  apply result_limbArray
  unfold mid.p521.FieldElement.sqr mid.p521.FieldElement.Insts.CoreDefaultDefault.default
    core.default.DefaultArray.default
  step as ⟨r, hr⟩
  simp only [value] at hr
  simpa only [pow_two, ZMod.val_mul] using hr a.val_lt

theorem add (a b : ZMod p521) :
    mid.p521.FieldElement.add (repr a) (repr b) = ok (repr (a + b)) := by
  apply result_limbArray
  unfold mid.p521.FieldElement.add mid.p521.FieldElement.Insts.CoreDefaultDefault.default
    core.default.DefaultArray.default
  step as ⟨r, hr⟩
  simp only [value] at hr
  simpa only [ZMod.val_add] using hr a.val_lt b.val_lt

theorem neg (a : ZMod p521) :
    mid.p521.FieldElement.negate (repr a) = ok (repr (-a)) := by
  apply result_limbArray
  unfold mid.p521.FieldElement.negate mid.p521.FieldElement.Insts.CoreDefaultDefault.default
    core.default.DefaultArray.default
  step as ⟨r, hr⟩
  simp only [value] at hr
  simpa only [ZMod.neg_val'] using hr a.val_lt.le

end P521.Swu
-- END P521

end rind.x86_64
