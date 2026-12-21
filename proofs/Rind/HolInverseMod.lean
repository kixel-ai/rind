module
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.ModEq
@[expose] public section

namespace rind.spec

/-- HOL Light's `inverse_mod` from `Library/pocklington.ml`. For a noncoprime
argument the remainder is the gcd, and there can be several witnesses. -/
noncomputable def holInverseMod (m a : Nat) : Nat :=
  if m ≤ 1 then 1 else Classical.epsilon fun i => i < m ∧ a * i % m = Nat.gcd m a % m

theorem holInverseMod_spec {m a : Nat} (hm : 1 < m) (ha : Nat.Coprime m a) :
    holInverseMod m a < m ∧ a * holInverseMod m a % m = 1 := by
  have h1 : 1 % m = 1 := Nat.mod_eq_of_lt hm
  have hgcd : Nat.gcd m a % m = 1 := by
    rw [show Nat.gcd m a = 1 from ha, h1]
  obtain ⟨i, hi, hai⟩ := Nat.exists_mul_mod_eq_one_of_coprime ha.symm hm
  rw [holInverseMod, ite_eq_right (Nat.not_le_of_gt hm)]
  have hp := Classical.epsilon_spec (p := fun j => j < m ∧ a * j % m = Nat.gcd m a % m)
    ⟨i, hi, hai.trans hgcd.symm⟩
  exact ⟨hp.1, hp.2.trans hgcd⟩

theorem holInverseMod_mul_mod {m a i : Nat} (hm : 0 < m) (ha : Nat.Coprime a m)
    (hi : a * i % m = 1 % m) (factor : Nat) :
    holInverseMod m a * factor % m = i * factor % m := by
  by_cases h : m = 1
  · subst m
    exact (Nat.mod_one _).trans (Nat.mod_one _).symm
  have hbig : 1 < m := by omega
  have hs := (holInverseMod_spec hbig ha.symm).2
  have hc : holInverseMod m a ≡ i [MOD m] :=
    Nat.ModEq.cancel_right_of_coprime ha.symm (by
      rw [Nat.mul_comm (holInverseMod m a) a, Nat.mul_comm i a]
      exact hs.trans ((Nat.mod_eq_of_lt hbig).symm.trans hi.symm))
  exact hc.mul_right factor

/-- The prime-field routines return zero for a multiple of the modulus. -/
theorem primeInverseMod_spec {p a : Nat} (hp : Nat.Prime p) :
    let i := if p ∣ a then 0 else holInverseMod p a
    i < p ∧ (a % p = 0 → i = 0) ∧ (a % p ≠ 0 → a * i % p = 1) := by
  dsimp
  by_cases hd : p ∣ a
  · have hz := Nat.mod_eq_zero_of_dvd hd
    simp [hd, hz, hp.pos]
  · have hn : a % p ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
    have hi := holInverseMod_spec hp.one_lt ((hp.coprime_iff_not_dvd).2 hd)
    simp [hd, hn, hi.1, hi.2]

end rind.spec
