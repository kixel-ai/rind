module
public import Rind.X86_64.RsaLoad
public import Rind.Pratt
@[expose] public section

/-!
# The canonical RSA private exponent

Arithmetic specifications for the loops in `Exponents::derive`. The binary
GCD counts common factors of two, then exact division consumes one bit or
one word at a time. The translated loops refine these recurrences.
-/

namespace rind.x86_64.rsaGen

/-- The common power of two and the two ORed registers after `fuel`
iterations. When both are odd, the subtracted register is the even one. -/
def binary : Nat → Nat → Nat → Nat × Nat
  | 0, u, v => (1, u ||| v)
  | k + 1, u, v =>
    if u % 2 = 0 then
      if v % 2 = 0 then
        let r := binary k (u / 2) (v / 2)
        (2 * r.1, r.2)
      else binary k (u / 2) v
    else if v % 2 = 0 then binary k u (v / 2)
    else if u < v then binary k u ((v - u) / 2)
    else binary k ((u - v) / 2) v

private theorem halve (x : Nat) (hx : 0 < x) : (x / 2).size < x.size := by
  have h := Nat.size_pos.mpr hx
  have ht := Nat.size_le.mp (le_refl x.size)
  rw [show x.size = x.size - 1 + 1 by omega, pow_succ] at ht
  have := Nat.size_le.mpr (show x / 2 < 2 ^ (x.size - 1) by omega)
  omega

private theorem gcd_half (x y : Nat) (hx : x % 2 = 0) (hy : y % 2 ≠ 0) :
    (x / 2).gcd y = x.gcd y := by
  have hc : Nat.Coprime 2 y := Nat.coprime_two_left.mpr ⟨y / 2, by omega⟩
  rw [← hc.gcd_mul_left_cancel (x / 2), show 2 * (x / 2) = x by omega]

private theorem binary_zero_right (u : Nat) (hu : u % 2 ≠ 0) (k : Nat) :
    binary k u 0 = (1, u) := by
  induction k with
  | zero => simp [binary]
  | succ k ih => simp [binary, hu, ih]

private theorem binary_zero_left (v : Nat) (hv : v % 2 ≠ 0) (k : Nat) :
    binary k 0 v = (1, v) := by
  induction k with
  | zero => simp [binary]
  | succ k ih => simp [binary, hv, ih]

/-- Each nonstationary iteration shortens at least one register. -/
theorem binary_spec (k u v : Nat) (h : u.size + v.size ≤ k) (hp : 0 < u + v) :
    let r := binary k u v
    r.1 * r.2 = u.gcd v ∧ r.2 % 2 = 1 := by
  induction k generalizing u v with
  | zero =>
    have := Nat.size_eq_zero.mp (show u.size = 0 by omega)
    have := Nat.size_eq_zero.mp (show v.size = 0 by omega)
    omega
  | succ k ih =>
    by_cases hu : u % 2 = 0
    · by_cases hv : v % 2 = 0
      · have hsum : (u / 2).size + (v / 2).size ≤ k := by
          have := Nat.size_le_size (Nat.div_le_self u 2)
          have := Nat.size_le_size (Nat.div_le_self v 2)
          rcases Nat.eq_zero_or_pos u with h0 | h0
          · have := halve v (by omega); omega
          · have := halve u h0; omega
        obtain ⟨he, ho⟩ := ih _ _ hsum (by omega)
        simp only [binary, hu, hv, ↓reduceIte, Nat.mul_assoc, he, ho, ← Nat.gcd_mul_left,
          show 2 * (u / 2) = u by omega, show 2 * (v / 2) = v by omega, and_self]
      · rcases Nat.eq_zero_or_pos u with rfl | hpos
        · simp [binary_zero_left v hv, show v % 2 = 1 by omega]
        have := halve _ hpos
        simpa only [binary, hu, hv, ↓reduceIte, gcd_half u v hu hv] using ih (u / 2) v (by omega) (by omega)
    · by_cases hv : v % 2 = 0
      · rcases Nat.eq_zero_or_pos v with rfl | hpos
        · simp [binary_zero_right u hu, show u % 2 = 1 by omega]
        have := halve _ hpos
        have he : u.gcd (v / 2) = u.gcd v := by rw [Nat.gcd_comm, gcd_half _ _ hv hu, Nat.gcd_comm]
        simpa only [binary, hu, hv, ↓reduceIte, he] using ih u (v / 2) (by omega) (by omega)
      · by_cases hlt : u < v
        · have := halve v (by omega)
          have := Nat.size_le_size (show (v - u) / 2 ≤ v / 2 by omega)
          have he : u.gcd ((v - u) / 2) = u.gcd v := by
            rw [Nat.gcd_comm, gcd_half _ _ (by omega) hu, Nat.gcd_comm, Nat.gcd_sub_self_right hlt.le]
          simpa only [binary, hu, hv, hlt, ↓reduceIte, he] using ih u ((v - u) / 2) (by omega) (by omega)
        · have := halve u (by omega)
          have := Nat.size_le_size (show (u - v) / 2 ≤ u / 2 by omega)
          have he := (gcd_half (u - v) v (by omega) hv).trans (Nat.gcd_sub_self_left (by omega))
          simpa only [binary, hu, hv, hlt, ↓reduceIte, he] using ih ((u - v) / 2) v (by omega) (by omega)

/-- Low-bit-first Hensel division. -/
def exactOdd : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, x, g => x % 2 + 2 * exactOdd k ((x - g * (x % 2)) / 2) g

theorem exactOdd_spec (k q g : Nat) (hg : g % 2 = 1) (hq : q < 2 ^ k) :
    exactOdd k (g * q) g = q := by
  induction k generalizing q with
  | zero => simp only [pow_zero] at hq; simp [exactOdd, show q = 0 by omega]
  | succ k ih =>
    rw [pow_succ] at hq
    have hbit : g * q % 2 = q % 2 := by rw [Nat.mul_mod, hg]; simp
    have he : g * q - g * (q % 2) = 2 * (g * (q / 2)) := by
      rw [← Nat.mul_sub, show q - q % 2 = 2 * (q / 2) by omega]; ring
    rw [exactOdd, hbit, he, Nat.mul_div_cancel_left _ (by decide), ih _ (by omega)]
    omega

def cofactor (bits x y : Nat) : Nat :=
  let r := binary (2 * bits) x y
  exactOdd bits (x / r.1) r.2

theorem cofactor_spec (bits x y : Nat) (hx : x < 2 ^ bits) (hy : y < 2 ^ bits) (hp : 0 < x) :
    cofactor bits x y = x / x.gcd y := by
  obtain ⟨he, ho⟩ := binary_spec (2 * bits) x y (by have := Nat.size_le.mpr hx; have := Nat.size_le.mpr hy; omega) (by omega)
  generalize hr : binary (2 * bits) x y = r at he ho
  have hg := Nat.gcd_pos_of_pos_left y hp
  have hs : 0 < r.1 := Nat.pos_of_mul_pos_right (he.symm ▸ hg)
  have hd := Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)
  have ht : x / r.1 = r.2 * (x / x.gcd y) := by
    rw [← Nat.mul_div_cancel_left (r.2 * _) hs, ← Nat.mul_assoc, he, hd]
  unfold cofactor
  simp only [hr]
  rw [ht, exactOdd_spec _ _ _ ho (lt_of_le_of_lt (Nat.div_le_self _ _) hx)]

abbrev E : Nat := 65537
abbrev W : Nat := 2 ^ 64

/-- Two folds of the alternating base-65536 digit sum, then the masked
subtraction. All intermediates are positive and fit a word. -/
def reduce (v : Nat) :=
  let x := v % 65536 + v / 65536^2 % 65536 + 2 * E - v / 65536 % 65536 - v / 65536^3 % 65536
  let y := x % 65536 + E - x / 65536 % 65536
  if y < E then y else y - E

theorem reduce_spec (v : Nat) (hv : v < W) : reduce v = v % E := by
  let x := v % 65536 + v / 65536^2 % 65536 + 2 * E - v / 65536 % 65536 - v / 65536^3 % 65536
  have hb : x ≤ 262144 := by unfold x E; omega
  have h1 : x + (v / 65536 - v / 65536^2 + v / 65536^3) * E = v + 2 * E := by
    have h2 : v / 65536 / 65536 = v / 65536 ^ 2 := Nat.div_div_eq_div_mul _ _ _
    have h3 : v / 65536 ^ 2 / 65536 = v / 65536 ^ 3 := Nat.div_div_eq_div_mul _ _ _
    have h4 : v / 65536 ^ 3 / 65536 = 0 := by rw [Nat.div_div_eq_div_mul]; exact Nat.div_eq_of_lt hv
    unfold x W E at *
    omega
  have h2 : x % E = v % E := by
    have := congrArg (· % E) h1
    simpa only [Nat.add_mul_mod_self_right] using this
  let y := x % 65536 + E - x / 65536 % 65536
  have hy : y < 2 * E := by unfold y E; omega
  have h3 : y + x / 65536 * E = x + 1 * E := by
    have : x / 65536 / 65536 = 0 := by omega
    unfold y E
    omega
  have h4 : y % E = x % E := by
    have := congrArg (· % E) h3
    simpa only [Nat.add_mul_mod_self_right] using this
  change (if y < E then y else y - E) = _
  rw [← h2, ← h4]
  unfold E at *
  split <;> omega

/-- The sum of at most 128 reduced words. -/
def wordSum : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x => reduce (x % W) + wordSum k (x / W)

theorem wordSum_spec (k x : Nat) (hx : x < W ^ k) :
    wordSum k x ≤ k * (E - 1) ∧ wordSum k x % E = x % E := by
  induction k generalizing x with
  | zero => simp only [pow_zero] at hx; simp [wordSum, show x = 0 by omega]
  | succ k ih =>
    rw [pow_succ, ← Nat.div_lt_iff_lt_mul (by decide : 0 < W)] at hx
    obtain ⟨hb, he⟩ := ih _ hx
    rw [wordSum, reduce_spec _ (Nat.mod_lt _ (by decide)), Nat.add_mod, he, Nat.mod_mod]
    have heq : (x % W + x / W) % E = x % E := by
      have h := congrArg (· % E) (Nat.mod_add_div x W)
      rw [Nat.add_mod, Nat.mul_mod, show W % E = 1 by decide, Nat.one_mul, ← Nat.add_mod] at h
      simpa only [Nat.add_mod_mod] using h
    exact ⟨by unfold E at *; omega, by rw [Nat.add_mod] at heq; exact heq⟩

/-- The 15 squarings and multiplications starting at x. -/
def fermat (x : Nat) : Nat → Nat
  | 0 => x
  | k + 1 => let y := fermat x k; reduce (reduce (y * y) * x)

theorem fermat_spec (x k : Nat) (hx : x < E) :
    fermat x k = x ^ (2 ^ (k + 1) - 1) % E := by
  induction k with
  | zero => simp [fermat, Nat.mod_eq_of_lt hx]
  | succ k ih =>
    have hb : fermat x k < E := ih ▸ Nat.mod_lt _ (by decide)
    have hmul : ∀ a b : Nat, a < E → b < E → a * b < W := by
      intro a b ha hb
      exact lt_trans (Nat.mul_lt_mul_of_le_of_lt ha.le hb (by decide : 0 < E)) (by decide)
    rw [fermat, reduce_spec _ (hmul _ _ hb hb), reduce_spec _ (hmul _ _ (Nat.mod_lt _ (by decide)) hx), ih]
    have hpow : 2 ^ (k + 1 + 1) - 1 = (2 ^ (k + 1) - 1) + (2 ^ (k + 1) - 1) + 1 := by
      have := Nat.two_pow_pos (k + 1)
      rw [pow_succ]
      omega
    rw [hpow, pow_succ x, pow_add x,
      Nat.mod_mul_mod (x ^ _) (x ^ _ % E), Nat.mul_mod_mod, Nat.mod_mul_mod]

/-- The Newton constant, computed at compile time in Rust. -/
def eInv := Nat.repeat (fun i : Nat => i * ((2 + W - E * i % W) % W) % W) 5 E

theorem inv_word : E * eInv % W = 1 := by decide +kernel

/-- Divide in place, starting at the low word and carrying the high
word of q·e plus the borrow from the subtraction. -/
def exactE : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, x, borrow =>
    let w := x % W
    let q := ((w + W - borrow) % W * eInv) % W
    let b := if w < borrow then 1 else 0
    q + W * exactE k (x / W) (q * E / W + b)

private theorem quotient_word (q b : Nat) (hb : b < E) :
    let w := (q * E + b) % W
    ((w + W - b) % W * eInv) % W = q % W ∧
      q % W * E / W + (if w < b then 1 else 0) = (q % W * E + b) / W ∧
      (q % W * E + b) / W < E := by
  dsimp only
  have hs : ((q * E + b) % W + W - b) % W = q * E % W := by unfold W E at *; omega
  rw [hs, Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.mul_mod_mod q, inv_word, Nat.mul_one]
  unfold W E at *
  split <;> omega

theorem exactE_spec (k q b : Nat) (hq : q < W ^ k) (hb : b < E) :
    exactE k ((q * E + b) % W ^ k) b = q := by
  induction k generalizing q b with
  | zero => rw [pow_zero] at hq; simp [exactE, show q = 0 by omega]
  | succ k ih =>
    rw [pow_succ, ← Nat.div_lt_iff_lt_mul (by decide : 0 < W)] at hq
    obtain ⟨hword, hcarry, hlt⟩ := quotient_word q b hb
    have ht : (q * E + b) / W = q / W * E + (q % W * E + b) / W := by
      unfold W E; omega
    simp only [exactE, pow_succ' W k, Nat.mod_mod_of_dvd _ (dvd_mul_right W (W ^ k)),
      hword, hcarry, Nat.mod_mul_right_div_self, ht, ih _ _ hq hlt, Nat.mod_add_div]

/-- `invert_e` keeps only the low k words of the multiply-add. -/
def invert (k m : Nat) : Option Nat :=
  let x := reduce (wordSum k m)
  if x = 0 then none else
    let t := E - fermat x 15
    some (exactE k ((m * t + 1) % W ^ k) 0)

/-- Unlike a check of the CRT congruences, this also bounds the quotient. -/
theorem invert_spec (k m d : Nat) (hk : k ≤ 128) (hm : 1 < m) (hw : m < W ^ k)
    (hd : invert k m = some d) : d < m := by
  obtain ⟨hs, he⟩ := wordSum_spec k m hw
  have hx : wordSum k m < W := by unfold E W at *; omega
  unfold invert at hd
  simp only [reduce_spec _ hx, he, fermat_spec _ _ (Nat.mod_lt m (by decide : 0 < E))] at hd
  split at hd
  · contradiction
  rename_i hn
  have hprime : Nat.Prime E := rind.spec.prime_of_lucas 3 [(2, 16)] (by decide +kernel) ⟨by norm_num, trivial⟩
  have hc : Nat.Coprime m E := (hprime.coprime_iff_not_dvd.mpr (mt Nat.mod_eq_zero_of_dvd hn)).symm
  let i := (m % E) ^ (2 ^ (15 + 1) - 1) % E
  have hi : m * i % E = 1 := by
    have h := Nat.ModEq.pow_card_sub_one_eq_one hprime hc
    unfold Nat.ModEq at h
    unfold i
    rw [← Nat.pow_mod, Nat.mul_mod_mod, ← pow_succ']
    exact h
  have hi' : i < E := Nat.mod_lt _ (by decide)
  have hit : 0 < i := Nat.pos_of_ne_zero (by intro hz; rw [hz] at hi; simp at hi)
  let a := m * (E - i) + 1
  have ha : a % E = 0 := by
    have hsum : a + m * i = m * E + 1 := by
      unfold a
      rw [Nat.mul_sub]; have := Nat.mul_le_mul_left m hi'.le; omega
    unfold E at hi hsum ⊢
    omega
  have hlt : a / E < m := by
    rw [Nat.div_lt_iff_lt_mul (by decide)]
    unfold a
    have := Nat.mul_le_mul_left m (show E - i ≤ E - 1 by omega)
    rw [Nat.mul_sub m E 1, Nat.mul_one] at this
    unfold E at *
    omega
  have hex := exactE_spec k (a / E) 0 (hlt.trans hw) (by decide)
  rw [Nat.add_zero, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero ha)] at hex
  change some (exactE k (a % W ^ k) 0) = some d at hd
  exact (Option.some.inj hd) ▸ (hex.symm ▸ hlt)

/-- Project `Exponents::derive` onto d. Dropping the further rejection tests
only enlarges the set of possible returned keys. The constructor checks the
other exponents, so the result theorem needs no claim about their derivation. -/
def derive (len p q : Nat) : Option Nat :=
  invert (2 * len) ((p - 1) * cofactor (64 * len) (q - 1) (p - 1))

theorem derive_spec (len p q d : Nat) (hl : len ≤ 64) (hp : 2 < p) (hq : 2 < q)
    (hpw : p < 2 ^ (64 * len)) (hqw : q < 2 ^ (64 * len)) (hd : derive len p q = some d) :
    d < Nat.lcm (p - 1) (q - 1) := by
  unfold derive at hd
  rw [cofactor_spec _ _ _ (by omega) (by omega) (by omega), Nat.gcd_comm] at hd
  have he : (p - 1) * ((q - 1) / Nat.gcd (p - 1) (q - 1)) = Nat.lcm (p - 1) (q - 1) := by
    rw [← Nat.mul_div_assoc _ (Nat.gcd_dvd_right _ _), ← Nat.gcd_mul_lcm,
      Nat.mul_div_cancel_left _ (Nat.gcd_pos_of_pos_left _ (by omega))]
  rw [he] at hd
  apply invert_spec _ _ _ (by omega) _ _ hd
  · have := Nat.le_of_dvd (Nat.lcm_pos (show 0 < p - 1 by omega) (show 0 < q - 1 by omega))
      (Nat.dvd_lcm_left _ _)
    omega
  · rw [← he]
    have hb : (q - 1) / Nat.gcd (p - 1) (q - 1) < 2 ^ (64 * len) :=
      lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    unfold W
    rw [← pow_mul, show 64 * (2 * len) = 64 * len + 64 * len by ring, pow_add]
    exact Nat.mul_lt_mul_of_le_of_lt (by omega) hb (by positivity)

end rind.x86_64.rsaGen
