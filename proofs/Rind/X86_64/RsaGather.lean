module
public import Rind.X86_64.S2nRsa
public import Rind.RsaLemmas
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.rsa

/-!
# RSA's table gather on x86_64, proven

`mont_exp` gathers a power by calling s2n-bignum's audited constant-time
`bignum_copy_row_from_table` routine over its 32-row table.
-/

namespace rind.x86_64.rsa

@[step]
theorem gather_spec (_havx : ∃ t, low.x86_64.cpu.HaveAvx2.check = ok t)
    (z powers : Slice U64) (i : U64) (hw4 : z.length % 4 = 0)
    (hp : powers.length = 32 * z.length) (hi : i.val < 32) (hw : z.length < 2 ^ 60) :
    low.x86_64.mont_exp.gather z powers i ⦃ r =>
      r.val = (powers.val.drop (i.val * z.length)).take z.length ⦄ := by
  unfold low.x86_64.mont_exp.gather
  step*
  subst i2
  have hwidth : z.length = (UScalar.cast UScalarTy.U64 (Slice.len z)).val := by
    have hb : z.length < 2 ^ 64 := by
      have hb' := (Slice.len z).hBounds
      rcases System.Platform.numBits_eq with h | h <;>
        simp only [UScalarTy.numBits, h] at hb' <;> omega
    rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, Slice.len_val, Nat.mod_eq_of_lt hb]
  have hrow : i.val * z.length + z.length ≤ powers.length := by
    calc
      i.val * z.length + z.length = (i.val + 1) * z.length := by
        simp [Nat.succ_mul]
      _ ≤ 32 * z.length := Nat.mul_le_mul_right _ (by omega)
      _ = powers.length := hp.symm
  have hdrop : z.length ≤ (powers.val.drop (i.val * z.length)).length := by
    simp only [List.length_drop, Slice.length]
    change z.length ≤ powers.length - i.val * z.length
    omega
  apply wordsNat_inj r.val ((powers.val.drop (i.val * z.length)).take z.length)
  · change r.length = _
    rw [List.length_take, Nat.min_eq_left hdrop, r_post]
  · rw [← hwidth] at r_post1
    exact r_post1

attribute [step] gather_spec

end rind.x86_64.rsa
