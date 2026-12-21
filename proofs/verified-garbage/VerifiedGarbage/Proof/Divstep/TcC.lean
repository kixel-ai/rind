module

public import VerifiedGarbage.Proof.Divstep.TcS
import VerifiedGarbage.Proof.Divstep.Iter
import VerifiedGarbage.Proof.Divstep.Batch
import VerifiedGarbage.Proof.Framework.Omega
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring

/-! # Inversion by batches of divsteps: a run from a seed, as a shared inversion has it -/

@[expose] public section

namespace VG.Proof.Divstep

/-! ## A run from `b = c`

A shared inversion starts `b` at a seed `c` rather than `1`, so that `a` ends
scaled by `c`: `invRunC` is `invRunS` from `b = c`, whose `d`, `f`, `g` are
`invRun`'s and whose `a`, `b` are `c` times its, modulo `p` (`invRunC_rel`). -/

/-- `invRunS` from `(d, f, g, a, b) = (1, p, x, 0, c)`. -/
def invRunC (N : Nat) (p m x c : Int) : Nat → IState
  | 0 => ⟨1, p, x, 0, c⟩
  | B + 1 => batchS N p m (invRunC N p m x c B)

theorem invRunC_one (N : Nat) (p m x : Int) : ∀ B, invRunC N p m x 1 B = invRunS N p m x B
  | 0 => rfl
  | B + 1 => by simp only [invRunC, invRunS, invRunC_one N p m x B]

/-- `mredRaw` of `c t` is `c` times `mred t`, modulo `p`. -/
theorem mredRaw_mul_cong {p m t c : Int} (hp : p % 2 = 1) (hp0 : 0 < p) (hm : (p * m + 1) % 2 ^ 64 = 0) :
    mredRaw p m (c * t) ≡ c * mred p m t [ZMOD p] := by
  apply cancel_pow2 (N := 64) hp hp0
  have e : 2 ^ 64 * mredRaw p m (c * t) ≡ c * t [ZMOD p] := by
    rw [mredRaw_spec hm]; exact Int.add_mul_emod_self_right _ _ _
  refine e.trans ?_
  have h := (mred_cong (t := t) hm).symm.mul_left c
  rw [show c * (2 ^ 64 * mred p m t) = 2 ^ 64 * (c * mred p m t) by ring] at h
  exact h

theorem invRunC_rel {N : Nat} {p m x c : Int} (hp : p % 2 = 1) (hp0 : 0 < p) (hm : (p * m + 1) % 2 ^ 64 = 0) :
    ∀ B, (invRunC N p m x c B).d = (invRun N p m x B).d ∧ (invRunC N p m x c B).f = (invRun N p m x B).f ∧
      (invRunC N p m x c B).g = (invRun N p m x B).g ∧
      (invRunC N p m x c B).a ≡ c * (invRun N p m x B).a [ZMOD p] ∧
      (invRunC N p m x c B).b ≡ c * (invRun N p m x B).b [ZMOD p]
  | 0 => ⟨rfl, rfl, rfl, by simp [invRunC, invRun, Int.ModEq], by simp [invRunC, invRun, Int.ModEq]⟩
  | B + 1 => by
    obtain ⟨hd, hf, hg, ha, hb⟩ := invRunC_rel (N := N) (x := x) (c := c) hp hp0 hm B
    simp only [invRunC, invRun, batchS, batch]
    rw [hd, hf, hg]
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩
    · refine (mredRaw_cong hp hp0 hm (((ha.mul_left _).add (hb.mul_left _)).trans ?_)).trans
        (mredRaw_mul_cong hp hp0 hm)
      rw [show ∀ u v a b : Int, u * (c * a) + v * (c * b) = c * (u * a + v * b) from fun _ _ _ _ => by ring]
    · refine (mredRaw_cong hp hp0 hm (((ha.mul_left _).add (hb.mul_left _)).trans ?_)).trans
        (mredRaw_mul_cong hp hp0 hm)
      rw [show ∀ u v a b : Int, u * (c * a) + v * (c * b) = c * (u * a + v * b) from fun _ _ _ _ => by ring]

/-- `a`, `b` stay in `(-p, 2p)`, from `c` in it. -/
theorem invRunC_range {N : Nat} (hN : N ≤ 62) {p m x c : Int} (hp1 : 1 < p) (hm : (p * m + 1) % 2 ^ 64 = 0)
    (hc0 : -p < c) (hc1 : c < 2 * p) :
    ∀ B, -p < (invRunC N p m x c B).a ∧ (invRunC N p m x c B).a < 2 * p ∧
      -p < (invRunC N p m x c B).b ∧ (invRunC N p m x c B).b < 2 * p
  | 0 => by simp only [invRunC]; omega_arith
  | B + 1 => by
    obtain ⟨a0, a1, b0, b1⟩ := invRunC_range (x := x) hN hp1 hm hc0 hc1 B
    set s := invRunC N p m x c B
    obtain ⟨bu, bq⟩ := msteps_bnd s.d s.f s.g N
    have ha : |s.a| ≤ 2 * p := abs_le.mpr ⟨by omega_arith, by omega_arith⟩
    have hb : |s.b| ≤ 2 * p := abs_le.mpr ⟨by omega_arith, by omega_arith⟩
    have rA := mredRaw_range (by omega_arith) hm (comb_le2 hN (by omega_arith) bu ha hb)
    have rB := mredRaw_range (by omega_arith) hm (comb_le2 hN (by omega_arith) bq ha hb)
    simp only [invRunC, batchS]
    exact ⟨rA.1, rA.2, rB.1, rB.2⟩

/-- Divsteps from `g = 0` keep `f`. -/
theorem divsteps_g0 : ∀ (k : Nat) (d f : Int), (divsteps k (d, f, 0)).2.1 = f
  | 0, _, _ => rfl
  | k + 1, d, f => by
    rw [divsteps, show divstep (d, f, 0) = (2 + d, f, 0) by simp [divstep]]
    exact divsteps_g0 k _ _

/-- The inversion of `0` ends with `f = p`. -/
theorem invRun_f_zero {N : Nat} {p m : Int} (hp : p % 2 = 1) (B : Nat) : (invRun N p m 0 B).f = p := by
  obtain h := (invRun_dfg (N := N) (m := m) (x := 0) hp B).1
  obtain e : (invRun N p m 0 B).f = (divsteps (N * B) (1, p, 0)).2.1 := by rw [← h]
  rw [e, divsteps_g0]

end VG.Proof.Divstep

namespace VG.Proof.Weierstrass

/-- A signed number of `n + 1` words, of magnitude below `2^(64 n)`, is negative iff its top word's top bit is set. -/
theorem top_sign {W n : Nat} {f : Int} (hW : W < 2 ^ (64 * (n + 1)))
    (hf : (W : Int) % ((2 ^ (64 * (n + 1)) : Nat) : Int) = f % ((2 ^ (64 * (n + 1)) : Nat) : Int))
    (hf0 : -((2 ^ (64 * n) : Nat) : Int) < f) (hf1 : f < ((2 ^ (64 * n) : Nat) : Int)) :
    2 ^ (64 * n) * 2 ^ 63 ≤ W ↔ f < 0 := by
  rw [show 64 * (n + 1) = 64 * n + 64 by omega_using [], Nat.pow_add,
    show (2 : Nat) ^ 64 = 18446744073709551616 from rfl] at hW hf
  rw [show (2 : Nat) ^ 63 = 9223372036854775808 from rfl]
  generalize 2 ^ (64 * n) = Q at *
  obtain hQ : 0 < Q := by omega_using [hf0, hf1]
  rw [Int.emod_eq_of_lt (by omega_using []) (by push_cast; omega_using [hW])] at hf
  by_cases h : f < 0
  · rw [← Int.add_mul_emod_self_left f ((Q * 18446744073709551616 : Nat) : Int) 1,
      Int.emod_eq_of_lt (by push_cast; omega_using [h, hf0, hQ]) (by push_cast; omega_using [h])] at hf
    push_cast at hf
    simp only [h, iff_true]; omega_using [hf, hf0, hQ]
  · rw [Int.emod_eq_of_lt (by omega_using [h]) (by push_cast; omega_using [hf1, hQ])] at hf
    simp only [h, iff_false]; omega_using [hf, hf1, hQ]

end VG.Proof.Weierstrass
