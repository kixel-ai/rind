module
public import Rind.P256Multiples
@[expose] public section
open rind.spec

/-! Signed radix-64 digits of a reduced scalar. At each stage the
accumulator represents all lower windows minus the outgoing carry.
A digit of -32 never occurs, so the lower bound is strict. -/

namespace rind.armv7.nist.comb

def chunk (k i : Nat) : Nat := k / 64 ^ i % 64

def term (i d s : Nat) : Int := if s = 0 then ↑(64 ^ i * d : Nat) else -↑(64 ^ i * d : Nat)

structure Prefix (k i c : Nat) (a : Int) : Prop where
  carry : c ≤ 1
  total : a + (↑(k / 64 ^ i + c : Nat) : Int) * 64 ^ i = k
  lo : -(64 ^ i) < 2 * a
  hi : a < 64 ^ i

variable {k i c d s : Nat} {a : Int}

theorem start (k : Nat) : Prefix k 0 0 0 := by constructor <;> simp

structure Digit (v d s : Nat) : Prop where
  sign : s = if v ≤ 32 then 0 else 1
  mag : d = if v ≤ 32 then v else 64 - v

theorem Digit.bounds (h : Digit (chunk k i + c) d s) : d ≤ 32 ∧ s ≤ 1 := by
  obtain ⟨hs, hd⟩ := h
  unfold chunk at hs hd
  split_ifs at hs hd <;> omega

private theorem digit_value (h : Digit (chunk k i + c) d s) (hc : c ≤ 1) :
    ∃ e : Int, -31 ≤ e ∧ e ≤ 32 ∧ term i d s = e * 64 ^ i ∧
      e + (↑s : Int) * 64 = ↑(chunk k i + c : Nat) := by
  obtain ⟨hs, hd⟩ := h
  unfold chunk at *
  split_ifs at hs hd
  · refine ⟨d, by omega, by omega, ?_, by omega⟩
    rw [term, hs, ite_eq_left rfl, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm]
  · refine ⟨-(d : Int), by omega, by omega, ?_, by omega⟩
    simp [term, hs, mul_comm]

theorem Prefix.next (h : Prefix k i c a) (hd : Digit (chunk k i + c) d s) :
    Prefix k (i + 1) s (a + term i d s) := by
  obtain ⟨e, hl, hu, ht, he⟩ := digit_value hd h.carry
  have hb : 0 < (64 : Int) ^ i := by positivity
  rw [ht]
  refine ⟨(hd.bounds).2, ?_, ?_, ?_⟩
  · rw [pow_succ, pow_succ, ← Nat.div_div_eq_div_mul, ← h.total]
    have hv : (↑(k / 64 ^ i + c : Nat) : Int) =
        e + (↑(k / 64 ^ i / 64 + s : Nat) : Int) * 64 := by unfold chunk at he; omega
    rw [hv]
    ring
  · rw [pow_succ]
    linarith [h.lo, mul_le_mul_of_nonneg_right hl hb.le]
  · rw [pow_succ]
    linarith [h.hi, mul_le_mul_of_nonneg_right hu hb.le]

private theorem last (h : Prefix k 42 c a) (hk : k < n256) (hd : Digit (chunk k 42 + c) d s) :
    s = 0 ∧ d ≤ 16 ∧ a + term 42 d s = k := by
  have hc := h.carry
  have hn := (h.next hd).total
  obtain ⟨hs, hd⟩ := hd
  unfold n256 at hk
  unfold chunk at hs hd
  norm_num at hs hd hn
  split_ifs at hs hd <;> omega

theorem finish (h : Prefix k 43 c a) (hk : k < n256) : a = k := by
  obtain ⟨hc, ht, hl, _⟩ := h
  unfold n256 at hk
  norm_num at ht hl
  omega

/-- In the top row a carry can select 16 times 2^252. In that case the
entry exceeds n and the lower digits are negative. Compare to the
equivalent entry reduced by n. -/
theorem distinct (h : Prefix k i c a) (hk : k < n256) (hi : i < 43)
    (hd : Digit (chunk k i + c) d s) (hpos : d ≠ 0) :
    p256ZPow p256G a ≠ p256ZPow p256G (term i d s) := by
  have ho := p256_order p256G p256OnCurve_G (by simp [p256G])
  have hl := h.lo
  have hu := h.hi
  have hb : 0 < (64 : Int) ^ i := by positivity
  have hmin : (64 : Int) ^ i ≤ ↑(64 ^ i * d : Nat) := by
    push_cast
    exact le_mul_of_one_le_right hb.le (by omega)
  have hne : a ≠ term i d s := by unfold term; split <;> omega
  by_cases h42 : i = 42
  · subst i
    obtain ⟨rfl, h16, he⟩ := last h hk hd
    by_cases htop : d = 16
    · subst d
      have hn : p256ZPow p256G n256 = none := by
        obtain ⟨X, hX, _, hn⟩ := fromM_G
        rw [← hX, P256Laws.zpow_natCast, p256Pow, rind.spec.nist.pow_fromM, hn]
        rfl
      have hr : p256ZPow p256G (term 42 16 0) = p256ZPow p256G (term 42 16 0 - n256) := by
        rw [sub_eq_add_neg, add_comm, ← p256Laws.mul_zpow _ p256OnCurve_G,
          ← p256Laws.neg_zpow _ p256OnCurve_G, hn, show p256Neg none = none by rfl,
          p256Laws.mul_none _ (p256Laws.zpow_onCurve _ p256OnCurve_G _)]
      rw [hr]
      unfold n256 at hk
      norm_num [term] at he hl hu
      apply p256Laws.zpow_ne _ p256OnCurve_G ho <;> norm_num [term, n256] <;> omega
    apply p256Laws.zpow_ne _ p256OnCurve_G ho _ _ hne
    unfold term n256
    norm_num at hl hu ⊢
    omega
  · apply p256Laws.zpow_ne _ p256OnCurve_G ho _ _ hne
    have hp : (64 : Int) ^ i ≤ 64 ^ 41 := pow_le_pow_right₀ (by norm_num) (by omega)
    have hmax : (↑(64 ^ i * d : Nat) : Int) ≤ 64 ^ i * 32 := by
      push_cast
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (hd.bounds).1) hb.le
    unfold term n256
    norm_num at hp
    split <;> omega

end rind.armv7.nist.comb
