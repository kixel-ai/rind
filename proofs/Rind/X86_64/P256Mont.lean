module
public import Rind.X86_64.P256Agree
public import Rind.LimbArray
public import Rind.P256Group
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.x86_64.nist

/-! Montgomery representatives and repeated squaring, shared by SEC 1
decompression and hash-to-curve. -/

set_option exponentiation.threshold 576

namespace rind.x86_64

/-- The reduced Montgomery representative x·R mod p. -/
def swuMont {p : Nat} (k : Usize) (r x : ZMod p) := limbArray k (x * r).val

theorem mont_mul_value {p : Nat} [NeZero p] (r : ZMod p) (inv : Nat)
    (hr : r * (inv : ZMod p) = 1) (a b : ZMod p) :
    inv * (a * r).val * (b * r).val % p = ((a * b) * r).val := by
  rw [← ZMod.val_natCast]
  congr 1
  simp only [Nat.cast_mul, ZMod.natCast_zmod_val]
  linear_combination (a * b * r) * hr

theorem mont_add_value {p : Nat} [NeZero p] (r a b : ZMod p) :
    ((a * r).val + (b * r).val) % p = ((a + b) * r).val := by
  rw [add_mul, ZMod.val_add]

/-- A range loop of field squarings raises its input to 2^n. -/
theorem square_loop {C : Type} {p : ℕ} [Fact p.Prime] (repr : ZMod p → C)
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
        simp only [hs, bind_ok, WP.spec_ok]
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

theorem mont_demont_value {p : ℕ} [NeZero p] (r a : ZMod p) (inv : ℕ)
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

theorem add (a b : ZMod p256) :
    mid.p256.FieldElement.add (repr a) (repr b) = ok (repr (a + b)) := by
  apply result_limbArray
  apply WP.spec_mono (fe_add_spec _ _ (by simpa [feNat] using (a * R).val_lt)
    (by simpa [feNat] using (b * R).val_lt))
  intro x hx
  simpa only [feNat, value, mont_add_value] using hx

theorem sqr_n (h : Runs) (a : ZMod p256) (n : Usize) :
    mid.p256.FieldElement.mont_sqr_n (repr a) n = ok (repr (a ^ (2 ^ n.val))) :=
  square_loop repr mid.p256.FieldElement.mont_sqr (sqr h) a n

theorem demont (h : Runs) (a : ZMod p256) :
    mid.p256.FieldElement.demont (repr a) = ok (limbArray 4#usize a.val) := by
  apply result_limbArray
  apply WP.spec_mono (demont_spec h _ (by simpa [feNat] using (a * R).val_lt))
  intro y hy
  simpa only [feNat, value, mont_demont_value R a _ inverse] using hy

end P256.Swu

end rind.x86_64
