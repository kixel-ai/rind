module
public import Rind.Aarch64.BnMontCopy
@[expose] public section

open VG VG.AArch64 Rind.AArch64.BnMulMont rind.aarch64.asm rind.mont
namespace rind.aarch64.bn
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

variable {p : Args} {s u : S} {i j : Nat} {t : Digits}

theorem chosen_eq (t n : Digits) (k : Nat) (hn : 0 < val n k)
    (ht : val t (k+1) < 2 * val n k) :
    val (chosen t n k) k = val t (k+1) % val n k := by
  obtain ⟨hm, hs, he⟩ := select_nat t n k hn ht
  have htk : (t k).toNat ≤ 1 := by
    have hv : val t (k+1) = val t k + (t k).toNat * 2^(64*k) := rfl
    have := val_lt n k
    by_contra! h
    have := Nat.mul_le_mul_right (2^(64*k)) (show 2 ≤ (t k).toNat by omega)
    omega
  have hc : noBorrow t n k = decide (mask t n k = 0) := by
    have small (x : W) (hx : x.toNat ≤ 1) : x = 0 ∨ x = 1 := by
      rcases Nat.eq_zero_or_pos x.toNat with h | h
      · exact .inl (BitVec.eq_of_toNat_eq h)
      · exact .inr (BitVec.eq_of_toNat_eq (by simp; omega))
    unfold mask at hm
    unfold noBorrow mask
    rcases small _ htk with e | e <;> rw [e] at hm ⊢ <;> cases hb : borrow t n k <;>
      rw [hb] at hm <;> first | decide | exact False.elim ((by decide : ¬(1#64 - 0 -
        (BitVec.ofBool false).setWidth 64 = 0 ∨ 1#64 - 0 - (BitVec.ofBool false).setWidth 64 = -1)) hm)
  have eq : chosen t n k = select t n k := by
    funext i
    by_cases h : mask t n k = 0 <;> simp [chosen, select, hc, h]
  rw [eq, ← he, Nat.mod_eq_of_lt hs]

theorem reduce_mod {A B N R T Q : Nat} (hN : 0 < N) (cop : Nat.Coprime R N)
    (bound : A * B ≤ R * N) (hQ : Q < R) (e : R * T = A * B + Q * N) :
    T < 2 * N ∧ T % N = spec.holInverseMod N R * (A * B) % N := by
  constructor
  · have hq := Nat.mul_lt_mul_of_pos_right hQ hN
    apply Nat.lt_of_mul_lt_mul_left (a := R)
    rw [e, Nat.mul_left_comm R 2]
    omega
  · by_cases hn : N = 1
    · simp [hn, Nat.mod_one]
    have hi := (spec.holInverseMod_spec (by omega : 1 < N) cop.symm).2
    have eq : R * T ≡ A * B [MOD N] := by rw [Nat.ModEq, e, Nat.add_mul_mod_self_right]
    have inv : R * spec.holInverseMod N R ≡ 1 [MOD N] := hi.trans (Nat.mod_eq_of_lt (by omega)).symm
    apply Nat.ModEq.cancel_left_of_coprime cop.symm
    rw [← Nat.mul_assoc R]
    exact eq.trans (by simpa only [one_mul] using (inv.mul_right (A*B)).symm)

theorem output (inverse : (val (p.n s) p.k * (p.w s).toNat + 1) % 2^64 = 0) (h : Result (p.a s) (p.b s) (p.n s) t p.k p.k)
    (out : Prefix u.vg.mem p.z (chosen t (p.n s) p.k) p.k)
    (bound : val (p.a s) p.k * val (p.b s) p.k ≤ 2^(64*p.k) * val (p.n s) p.k) :
    val (words u.vg.mem p.z) p.k =
      spec.holInverseMod (val (p.n s) p.k) (2^(64*p.k)) * (val (p.a s) p.k * val (p.b s) p.k) %
        val (p.n s) p.k := by
  have odd : val (p.n s) p.k % 2 = 1 := by
    have he := congrArg (· % 2) inverse
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), Nat.add_mod, Nat.mul_mod] at he
    by_contra hne
    rw [show val (p.n s) p.k % 2 = 0 by omega] at he
    simp at he
  have pos : 0 < val (p.n s) p.k := by omega
  have cop : Nat.Coprime (2^(64*p.k)) (val (p.n s) p.k) :=
    Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr odd))
  obtain ⟨Q, hQ, e⟩ := h
  obtain ⟨ht, he⟩ := reduce_mod pos cop bound hQ e
  rw [← he, ← chosen_eq _ _ _ pos ht]
  exact gsum_congr fun i hi => congrArg BitVec.toNat (out i hi)

end rind.aarch64.bn
