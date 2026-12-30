module
public import Rind.Parts
public import Rind.X86_64.ChaCha20.Funs
@[expose] public section
open Aeneas Aeneas.Std Result

/-!
# ChaCha20-Poly1305's length checks and associated data in parts

`mid::chacha20poly1305` and `mid::xchacha20poly1305` refuse a message their
32-bit block counter does not cover, and associated data whose parts' total
length overflows. `sole_part` finds the one slice the one-pass kernels read.
-/

namespace rind.x86_64.chacha20

/-- What the API refuses: parts of associated data whose total length
overflows, or a message past 2^38 - 64 bytes. -/
abbrev TooLong (aad : Slice (Slice U8)) (len : Nat) : Prop :=
  Usize.max < (joined aad).length ∨ 2 ^ 38 - 64 < len

/-- From block 1, the 32-bit block counter covers 2^38 - 64 bytes. -/
theorem chacha20_check_counter_spec (len : Usize) :
    mid.chacha20.check_counter 1#u32 len ⦃ r =>
      r = if len.val ≤ 2 ^ 38 - 64 then .Ok () else .Err .WrongLength ⦄ := by
  unfold mid.chacha20.check_counter
  simp only [div_ceil_eq]
  simp only [lift, bind_ok, show ¬ (64#usize : Usize).val = 0 by decide, ↓reduceDIte]
  have h1 : (core.convert.num.FromU64U32.from 1#u32 : U64).val = 1 := rfl
  have hb : len.val < 2 ^ 64 := by
    have := len.hmax
    rcases System.Platform.numBits_eq with h | h
    · simp_all [UScalarTy.Usize_numBits_eq]; omega
    · simp_all [UScalarTy.Usize_numBits_eq]
  have hm : (len.val + 64 - 1) / 64 % 2 ^ UScalarTy.U64.numBits = (len.val + 63) / 64 := by
    rw [UScalarTy.U64_numBits_eq]; apply Nat.mod_eq_of_lt; omega
  step*
  all_goals simp only [h1, UScalar.cast_val_eq, UScalar.ofNatCore_val_eq] at *
  all_goals simp only [hm] at *
  all_goals first
    | scalar_tac
    | (have h4 : i4.val = 2 ^ 32 := by rw [i4_post]; simp [Nat.shiftLeft_eq, U64.size, U64.numBits]
       first
        | (rw [ite_eq_right (by intro; scalar_tac)])
        | (rw [ite_eq_left (by scalar_tac)]))

/-- `total_len` adds the parts' lengths, or refuses a sum that overflows. -/
theorem total_len_spec (parts : Slice (Slice U8)) :
    mid.util.total_len parts ⦃ r =>
      if Usize.max < (joined parts).length then r = .Err .WrongLength
      else ∃ t, r = .Ok t ∧ t.val = (joined parts).length ⦄ := by
  unfold mid.util.total_len
  apply WP.spec_mono (total_len_from_spec error.Error.WrongLength mid.util.total_len_from
    (fun parts i n total => by
      rw [mid.util.total_len_from]
      split
      · exact congrArg _ (funext fun half => congrArg _ (funext fun r => by cases r <;> rfl))
      · rfl)
    parts _ 0#usize (Slice.len parts) 0#usize rfl (by simp [Slice.len_val]))
  intro r hr
  simpa [Slice.len_val, joinedRange_all] using hr

/-- `sole_part` gives the bytes of one part or none, and nothing for more. -/
theorem sole_spec (aad : Slice (Slice U8)) :
    mid.util.sole_part aad ⦃ o => (o = none → 1 < aad.val.length) ∧
      ∀ s, o = some s → s.val = joined aad ∧ aad.val.length ≤ 1 ⦄ := by
  unfold mid.util.sole_part
  exact sole_part_spec aad

/-- `check_lengths` refuses what sealing does. -/
theorem check_lengths_spec (aad : Slice (Slice U8)) (len : Usize) :
    mid.chacha20poly1305.check_lengths aad len ⦃ r =>
      r = if TooLong aad len.val then .Err .WrongLength else .Ok () ⦄ := by
  unfold mid.chacha20poly1305.check_lengths
  apply WP.spec_bind (total_len_spec aad)
  intro r hr
  unfold TooLong
  by_cases hm : Usize.max < (joined aad).length
  · rw [ite_eq_left hm] at hr
    subst hr
    simp only [hm, true_or, ite_true, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
  · rw [ite_eq_right hm] at hr
    obtain ⟨n, rfl, -⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply WP.spec_mono (chacha20_check_counter_spec len)
    rintro r rfl
    by_cases hb : len.val ≤ 2 ^ 38 - 64
    · rw [ite_eq_left hb, ite_eq_right (by omega)]
    · rw [ite_eq_right hb, ite_eq_left (by omega)]

end rind.x86_64.chacha20
