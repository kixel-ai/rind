module
public import Rind.X86_64.Nist.Funs
public import Rind.Nist
public import Rind.LimbArray
public import Rind.X86_64.P256Agree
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

/-- The reduced Montgomery representative x·R mod p. -/
def swuMont {p : Nat} (k : Usize) (r x : ZMod p) := limbArray k (x * r).val

private theorem mont_mul_value {p : Nat} [NeZero p] (r : ZMod p) (inv : Nat)
    (hr : r * (inv : ZMod p) = 1) (a b : ZMod p) :
    inv * (a * r).val * (b * r).val % p = ((a * b) * r).val := by
  rw [← ZMod.val_natCast]
  congr 1
  simp only [Nat.cast_mul, ZMod.natCast_zmod_val]
  linear_combination (a * b * r) * hr

private theorem mont_add_value {p : Nat} [NeZero p] (r a b : ZMod p) :
    ((a * r).val + (b * r).val) % p = ((a + b) * r).val := by
  rw [add_mul, ZMod.val_add]

/-- A range loop of field squarings raises its input to 2^n. -/
private theorem square_loop {C : Type} {p : ℕ} [Fact p.Prime] (repr : ZMod p → C)
    (square : C → Result C) (hs : ∀ a, square (repr a) = ok (repr (a ^ 2)))
    (x : ZMod p) (n : Usize) :
    let body := fun (s : core.ops.range.Range Usize × C) => do
      let (o, it) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize s.1
      match o with
      | none => ok (ControlFlow.done s.2)
      | some _ => let r ← square s.2
                  ok (ControlFlow.cont (it, r))
    loop body (⟨0#usize, n⟩, repr x) = ok (repr (x ^ (2 ^ n.val))) := by
  intro body
  have run : loop body (⟨0#usize, n⟩, repr x) ⦃ v => v = repr (x ^ (2 ^ n.val)) ⦄ := by
    apply loop.spec_decr_nat (fun s => n.val - s.1.start.val)
      (fun s => s.1.start.val ≤ n.val ∧ s.1.end = n ∧ s.2 = repr (x ^ (2 ^ s.1.start.val)))
    · rintro ⟨it, v⟩ ⟨hle, he, hv⟩
      simp only at hle he hv ⊢
      subst v
      dsimp only [body]
      by_cases hlt : it.start.val < it.end.val
      · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
        subst o
        simp only [hs, bind_tc_eq, bind_ok, WP.spec_ok]
        rw [he] at hlt
        refine ⟨by omega, hen.trans he, ?_, by omega⟩
        rw [hst, pow_succ 2, pow_mul]
      · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, _⟩
        subst o
        rw [he] at hlt
        simp [show it.start.val = n.val by omega]
    · simp
  cases e : loop body (⟨0#usize, n⟩, repr x) with
  | ret v => exact congrArg ok (by simpa [e] using run)
  | div | vis _ _ => simp [e] at run

private theorem post_eq {C : Type} {m : Result C} {v : C} (h : m ⦃ x => x = v ⦄) : m = ok v := by
  cases m with
  | ret _ => exact congrArg ok (by simpa using h)
  | vis _ _ | div => simp at h

private theorem mont_demont_value {p : ℕ} [NeZero p] (r a : ZMod p) (inv : ℕ)
    (hr : r * (inv : ZMod p) = 1) : inv * (a * r).val % p = a.val := by
  rw [← ZMod.val_natCast]
  congr 1
  simp only [Nat.cast_mul, ZMod.natCast_zmod_val]
  linear_combination a * hr

namespace P256.Swu

abbrev R : ZMod p256 := 2 ^ 256
abbrev repr (a : ZMod p256) : mid.p256.FieldElement := swuMont 4#usize R a

@[simp] theorem value (a : ZMod p256) : wordsNat (repr a).val = (a * R).val :=
  limbArray_value (lt_trans (ZMod.val_lt _) p256_lt)

private theorem inverse : R * (p256RInv : ZMod p256) = 1 := by decide +kernel

theorem mul (h : Runs) (a b : ZMod p256) :
    mid.p256.FieldElement.mont_mul (repr a) (repr b) = ok (repr (a * b)) := by
  apply result_limbArray
  apply WP.spec_mono (mont_mul_spec h _ _ (by simpa [feNat] using (a * R).val_lt)
    (by simpa [feNat] using (b * R).val_lt))
  intro x hx
  simpa only [feNat, value, mont_mul_value R _ inverse] using hx

theorem sqr (h : Runs) (a : ZMod p256) :
    mid.p256.FieldElement.mont_sqr (repr a) = ok (repr (a ^ 2)) := by
  apply result_limbArray
  apply WP.spec_mono (mont_sqr_spec h _ (by simpa [feNat] using (a * R).val_lt))
  intro x hx
  simpa only [feNat, value, pow_two, ← mul_assoc, mont_mul_value R _ inverse] using hx

theorem sqr_n (h : Runs) (a : ZMod p256) (n : Usize) :
    mid.p256.FieldElement.mont_sqr_n (repr a) n = ok (repr (a ^ (2 ^ n.val))) :=
  square_loop repr mid.p256.FieldElement.mont_sqr (sqr h) a n

theorem add (a b : ZMod p256) :
    mid.p256.FieldElement.add (repr a) (repr b) = ok (repr (a + b)) := by
  apply result_limbArray
  apply WP.spec_mono (fe_add_spec _ _ (by simpa [feNat] using (a * R).val_lt)
    (by simpa [feNat] using (b * R).val_lt))
  intro x hx
  simpa only [feNat, value, mont_add_value] using hx

theorem neg (a : ZMod p256) :
    mid.p256.FieldElement.negate_mod_p (repr a) = ok (repr (-a)) := by
  apply result_limbArray
  unfold mid.p256.FieldElement.negate_mod_p mid.p256.FieldElement.Insts.CoreDefaultDefault.default
    core.default.DefaultArray.default
  step as ⟨r, hr⟩
  simp only [value] at hr
  simpa only [neg_mul, ZMod.neg_val'] using hr (a * R).val_lt.le

theorem demont (h : Runs) (a : ZMod p256) :
    mid.p256.FieldElement.demont (repr a) = ok (limbArray 4#usize a.val) := by
  apply result_limbArray
  apply WP.spec_mono (demont_spec h _ (by simpa [feNat] using (a * R).val_lt))
  intro y hy
  simpa only [feNat, value, mont_demont_value R a _ inverse] using hy

end P256.Swu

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
  simpa only [neg_mul, ZMod.neg_val'] using hr (a * R).val_lt.le

theorem demont (h : Runs) (a : ZMod p384) :
    mid.p384.FieldElement.demont (repr a) = ok (limbArray 6#usize a.val) := by
  apply result_limbArray
  apply WP.spec_mono (demont_spec h _ (by simpa [feNat] using (a * R).val_lt))
  intro y hy
  simpa only [feNat, value, mont_demont_value R a _ inverse] using hy

end P384.Swu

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

end rind.x86_64
