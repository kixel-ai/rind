module
public import Rind.Spec.X25519
public import Rind.Spec.Bytes
public import Rind.SpecTest.Ed25519
@[expose] public section

/-! # Rind's X25519 spec, HOL Light's and RFC 7748's ladder

`rind.spec.hol.rfcx25519_eq` proves `rind.spec.rfcx25519` equal to
`Rind.HolX25519`'s transliteration of HOL Light's `rfcx25519` on every scalar
and coordinate, which grounds the spec that s2n-bignum's X25519 contracts state
their results in. `rind.spec.rfcx25519_eq_ladder` proves it RFC 7748's ladder
with conditional swaps, `rind.spec.montgomery.XZ.ladder`, which the portable
backend, HACL*'s specification, and verified-garbage's compute.

Both ladders compute the same projective pair at every bit: a clamped
scalar's top bit is bit 254, so RFC 7748's 255 steps start with the one
leading zero bit HOL Light's recursion skips, and its conditional swaps only
reorder the pair HOL Light's step selects. Neither needs the group law.
-/

namespace rind.spec.montgomery

/-! ## RFC 7748's ladder -/

/-- A projective u-coordinate `U / W`: RFC 7748's `x_i` and `z_i`. -/
@[ext]
structure XZ (F : Type*) where
  U : F
  W : F

namespace XZ

section Ring

variable {F : Type*} [CommRing F]

/-- RFC 7748 §5's doubling, `x_2 = AA * BB` and `z_2 = E * (AA + a24 * E)`. -/
def dbl (a24 : F) (P : XZ F) : XZ F :=
  let AA := (P.U + P.W) ^ 2
  let BB := (P.U - P.W) ^ 2
  let E := AA - BB
  ⟨AA * BB, E * (AA + a24 * E)⟩

/-- RFC 7748 §5's differential addition, `x_3 = (DA + CB)^2` and
`z_3 = x_1 * (DA - CB)^2`. -/
def add (P Q : XZ F) (x₁ : F) : XZ F :=
  let DA := (Q.U - Q.W) * (P.U + P.W)
  let CB := (Q.U + Q.W) * (P.U - P.W)
  ⟨(DA + CB) ^ 2, x₁ * (DA - CB) ^ 2⟩

/-- RFC 7748 §5's `cswap`. -/
def cswap (swap : Bool) (P Q : XZ F) : XZ F × XZ F := if swap then (Q, P) else (P, Q)

/-- The ladder's variables: `(x_2, z_2)`, `(x_3, z_3)`, and `swap`. -/
structure LadderState (F : Type*) where
  R₀ : XZ F
  R₁ : XZ F
  swap : Bool

/-- One iteration of RFC 7748 §5's loop, on bit `k_t`. -/
def ladderStep (a24 x₁ : F) (s : LadderState F) (kt : Bool) : LadderState F :=
  let R := cswap (s.swap ^^ kt) s.R₀ s.R₁
  ⟨dbl a24 R.1, add R.1 R.2 x₁, kt⟩

/-- RFC 7748 §5's loop over the bits `t - 1` down to 0 of `k`. -/
def ladderLoop (a24 x₁ : F) (k : Nat) : Nat → LadderState F → LadderState F
  | 0, s => s
  | t + 1, s => ladderLoop a24 x₁ k t (ladderStep a24 x₁ s (k.testBit t))

/-- The projective result of RFC 7748 §5's ladder over `bits` bits of `k`,
after its last conditional swap. -/
def ladderXZ (a24 : F) (bits k : Nat) (u : F) : XZ F :=
  let s := ladderLoop a24 u k bits ⟨⟨1, 0⟩, ⟨u, 1⟩, false⟩
  (cswap s.swap s.R₀ s.R₁).1

/-- From `u = 0`, the points a step doubles and adds are `(U, 0)` and `(0, W)`
in some order, so the ladder's result has `U = 0` or `W = 0`. -/
theorem ladderXZ_zero (a24 : F) (bits k : Nat) :
    (ladderXZ a24 bits k 0).U = 0 ∨ (ladderXZ a24 bits k 0).W = 0 := by
  have h : ∀ (t : Nat) (s : LadderState F),
      (s.R₀.U = 0 ∨ s.R₀.W = 0) → (s.R₁.U = 0 ∨ s.R₁.W = 0) →
      ((ladderLoop a24 0 k t s).R₀.U = 0 ∨ (ladderLoop a24 0 k t s).R₀.W = 0) ∧
        ((ladderLoop a24 0 k t s).R₁.U = 0 ∨ (ladderLoop a24 0 k t s).R₁.W = 0) := by
    intro t
    induction t with
    | zero => exact fun s h0 h1 => ⟨h0, h1⟩
    | succ t ih =>
      intro s h0 h1
      refine ih _ ?_ ?_
      · right
        simp only [ladderStep, cswap, dbl]
        split <;> [rcases h1 with h | h; rcases h0 with h | h] <;> rw [h] <;> ring
      · right
        simp only [ladderStep, add, zero_mul]
  obtain ⟨h0, h1⟩ := h bits ⟨⟨1, 0⟩, ⟨0, 1⟩, false⟩ (.inr rfl) (.inl rfl)
  simp only [ladderXZ, cswap]
  split <;> assumption

end Ring

/-- The affine coordinate, 0 where `W` is, as RFC 7748's `x_2 * z_2^(p - 2)`
is. -/
def toU {F : Type*} [Field F] (P : XZ F) : F := P.U / P.W

/-- RFC 7748 §5's ladder over `bits` bits of `k`. -/
def ladder {F : Type*} [Field F] (a24 : F) (bits k : Nat) (u : F) : F := (ladderXZ a24 bits k u).toU

theorem toU_eq_mul_pow_sub_two (P : XZ (ZMod p25519)) : P.toU = P.U * P.W ^ (p25519 - 2) := by
  rw [toU, div_eq_mul_inv]
  by_cases h : P.W = 0
  · rw [h, inv_zero, zero_pow (by decide)]
  · rw [inv_eq_of_mul_eq_one_right]
    rw [← pow_succ', show p25519 - 2 + 1 = p25519 - 1 by decide, ZMod.pow_card_sub_one_eq_one h]

theorem ladder_zero {F : Type*} [Field F] (a24 : F) (bits k : Nat) : ladder a24 bits k (0 : F) = 0 := by
  rw [ladder, toU, div_eq_zero_iff]
  exact ladderXZ_zero a24 bits k

end XZ

/-- RFC 7748 §5's `decodeScalar25519` on the number its bytes encode. -/
def clamp (k : Nat) : Nat := 2 ^ 254 + 8 * (k % 2 ^ 254 / 8)

theorem clamp_lt (k : Nat) : clamp k < 2 ^ 255 := by unfold clamp; omega

theorem two_pow_254_le_clamp (k : Nat) : 2 ^ 254 ≤ clamp k := by unfold clamp; omega

/-- A clamped scalar is the one `rfcx25519` ladders over. -/
theorem clamp_eq (k : Nat) : clamp k = 2 ^ 254 + (k % 2 ^ 254 - k % 8) := by unfold clamp; omega

end rind.spec.montgomery

namespace rind.spec.hol

open montgomery

local notation "F" => ZMod p25519

/-- HOL Light's `p_25519` is `p25519`. -/
theorem p_25519_eq : p_25519 = p25519 := by norm_num [p_25519, p25519]

/-- `rem &p_25519` is invisible in the field. -/
theorem cast_emod (a : Int) : ((a % (p_25519 : Int) : Int) : F) = a := by
  rw [p_25519_eq, ZMod.intCast_mod]

/-- An integer pair as a projective u-coordinate. -/
def toXZ (P : Int × Int) : XZ F := ⟨P.1, P.2⟩

/-- `montgomery_xzdouble` is RFC 7748's `xDBL` with `a24 = 121665`. -/
theorem toXZ_double (P : Int × Int) : toXZ (montgomery_xzdouble P) = XZ.dbl 121665 (toXZ P) := by
  obtain ⟨X, Z⟩ := P
  simp only [montgomery_xzdouble, toXZ, XZ.dbl, ring_add, ring_sub, ring_mul, ring_pow, ring_of_num,
    A_25519, cast_emod, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  ext <;> push_cast <;> ring

/-- `montgomery_xzdiffadd` from the base `(q, 1)` is RFC 7748's `xADD`. -/
theorem toXZ_diffadd (q : Int) (Pm Pn : Int × Int) :
    toXZ (montgomery_xzdiffadd (q, 1) Pm Pn) = XZ.add (toXZ Pn) (toXZ Pm) (q : F) := by
  obtain ⟨Xm, Zm⟩ := Pm
  obtain ⟨Xn, Zn⟩ := Pn
  simp only [montgomery_xzdiffadd, toXZ, XZ.add, ring_sub, ring_mul, ring_pow, ring_of_num,
    cast_emod, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_one]
  ext <;> push_cast <;> ring

/-- RFC 7748's `xADD` is symmetric in the two points it adds. -/
theorem xz_add_comm (P Q : XZ F) (u : F) : XZ.add P Q u = XZ.add Q P u := by
  simp only [XZ.add]
  ext <;> ring

/-- One step of the ladder on the pair `(n • P, (n + 1) • P)`, without its
conditional swaps. -/
def step (b : Bool) (u : F) (T : XZ F × XZ F) : XZ F × XZ F :=
  if b then (XZ.add T.1 T.2 u, XZ.dbl 121665 T.2) else (XZ.dbl 121665 T.1, XZ.add T.1 T.2 u)

/-- The pair a ladder state holds once its pending swap is applied. -/
def pair (s : XZ.LadderState F) : XZ F × XZ F := XZ.cswap s.swap s.R₀ s.R₁

/-- RFC 7748's step with its pending swap is `step` on the swapped pair. -/
theorem pair_ladderStep (u : F) (s : XZ.LadderState F) (b : Bool) :
    pair (XZ.ladderStep 121665 u s b) = step b u (pair s) := by
  obtain ⟨R₀, R₁, swap⟩ := s
  cases swap <;> cases b <;> simp [pair, XZ.ladderStep, XZ.cswap, step, xz_add_comm R₁ R₀]

/-- `x25519_ladderstep` from the base `(q, 1)` is `step`. -/
theorem toXZ_ladderstep (q : Int) (b : Bool) (S : (Int × Int) × (Int × Int)) :
    (toXZ (x25519_ladderstep b (q, 1) S).1, toXZ (x25519_ladderstep b (q, 1) S).2) =
      step b (q : F) (toXZ S.1, toXZ S.2) := by
  obtain ⟨P0, P1⟩ := S
  cases b <;> simp [x25519_ladderstep, step, toXZ_double, toXZ_diffadd]

/-- `x25519_ladder` at a positive `2 * m + b` steps from `m`. -/
theorem x25519_ladder_succ (P : Int × Int) {m : Nat} (b : Bool) (h : 0 < 2 * m + b.toNat) :
    x25519_ladder (2 * m + b.toNat) P = x25519_ladderstep b P (x25519_ladder m P) := by
  have hb : decide ((2 * m + b.toNat) % 2 = 1) = b := by cases b <;> simp
  have hm : (2 * m + b.toNat) / 2 = m := by
    cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
  rw [x25519_ladder]
  simp only [Nat.pos_iff_ne_zero.mp h, ↓reduceIte, hb, hm]

/-- The pair HOL Light's ladder computes on the base `(q, 1)`. -/
def holPair (q : Int) (m : Nat) : XZ F × XZ F :=
  (toXZ (x25519_ladder m (q, 1)).1, toXZ (x25519_ladder m (q, 1)).2)

/-- `holPair` at a positive `2 * m + b` is `step` from `m`. -/
theorem holPair_succ (q : Int) {m : Nat} (b : Bool) (h : 0 < 2 * m + b.toNat) :
    holPair q (2 * m + b.toNat) = step b (q : F) (holPair q m) := by
  rw [holPair, x25519_ladder_succ _ b h, toXZ_ladderstep]
  rfl

/-- From the pair for `m > 0`, RFC 7748's loop over the low `t` bits of `k`
reaches the pair for `m * 2 ^ t + k % 2 ^ t`. -/
theorem pair_ladderLoop (q : Int) (k : Nat) :
    ∀ (t m : Nat) (s : XZ.LadderState F), 0 < m → pair s = holPair q m →
      pair (XZ.ladderLoop 121665 (q : F) k t s) = holPair q (m * 2 ^ t + k % 2 ^ t)
  | 0, m, s, _, hs => by simpa [XZ.ladderLoop, Nat.mod_one] using hs
  | t + 1, m, s, hm, hs => by
    rw [XZ.ladderLoop]
    have hb := holPair_succ q (m := m) (k.testBit t) (by omega)
    rw [pair_ladderLoop q k t (2 * m + (k.testBit t).toNat) _ (by omega)
      (by rw [pair_ladderStep, hs, hb])]
    congr 1
    have hmod : k % 2 ^ (t + 1) = k % 2 ^ t + 2 ^ t * (k.testBit t).toNat := by
      rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
      have := Nat.mod_two_eq_zero_or_one (k / 2 ^ t)
      rcases this with h | h <;> simp [h]
    rw [hmod, pow_succ]
    ring

/-- RFC 7748's ladder over a scalar whose top bit is bit 254 ends on HOL
Light's projective result, exactly. -/
theorem ladderXZ_eq (q : Int) {k : Nat} (hk : 2 ^ 254 ≤ k) (hk' : k < 2 ^ 255) :
    XZ.ladderXZ (121665 : F) 255 k (q : F) = toXZ (x25519_ladder k (q, 1)).1 := by
  obtain ⟨j, rfl, hj⟩ : ∃ j, k = 2 ^ 254 + j ∧ j < 2 ^ 254 := ⟨k - 2 ^ 254, by omega, by omega⟩
  have hbit : (2 ^ 254 + j).testBit 254 = true := by
    rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hj, Bool.not_false]
  have h1 : pair (XZ.ladderStep 121665 (q : F) ⟨⟨1, 0⟩, ⟨(q : F), 1⟩, false⟩ true) = holPair q 1 := by
    rw [pair_ladderStep, show (1 : Nat) = 2 * 0 + true.toNat from rfl, holPair_succ q true (by simp)]
    congr 1
    simp [pair, XZ.cswap, holPair, x25519_ladder, toXZ]
  have hloop := pair_ladderLoop q (2 ^ 254 + j) 254 1 _ one_pos h1
  have hk2 : 1 * 2 ^ 254 + (2 ^ 254 + j) % 2 ^ 254 = 2 ^ 254 + j := by
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt hj, one_mul]
  rw [hk2] at hloop
  simp only [XZ.ladderXZ, XZ.ladderLoop, hbit]
  exact congrArg Prod.fst hloop

/-- `purex25519_def`'s final step is the affine coordinate `X / Z`, with
`x / 0 = 0`. -/
theorem div_eq (X Z : Int) :
    (if (Z % (p_25519 : Int)).toNat = 0 then 0
      else (X % (p_25519 : Int)).toNat * holInverseMod p_25519 (Z % (p_25519 : Int)).toNat % p_25519) =
      ((X : F) / (Z : F)).val := by
  have hp : (0 : Int) < p_25519 := by norm_num [p_25519]
  have hcast (a : Int) : (((a % (p_25519 : Int)).toNat : Nat) : F) = (a : F) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne'), cast_emod]
  have hzlt : (Z % (p_25519 : Int)).toNat < p_25519 := by
    have := Int.emod_lt_of_pos Z hp
    omega
  rw [← hcast X, ← hcast Z]
  generalize (X % (p_25519 : Int)).toNat = x
  generalize (Z % (p_25519 : Int)).toNat = z at hzlt
  by_cases hz : z = 0
  · simp only [hz, ↓reduceIte, Nat.cast_zero, div_zero, ZMod.val_zero]
  simp only [hz, ↓reduceIte]
  have hprime : p_25519.Prime := p_25519_eq ▸ p25519_prime
  have hcop : Nat.Coprime p_25519 z :=
    (Nat.Prime.coprime_iff_not_dvd hprime).2 (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hz) hzlt)
  have hinv := (holInverseMod_spec hprime.one_lt hcop).2
  have hmul : (z : F) * (holInverseMod p_25519 z : F) = 1 := by
    rw [← Nat.cast_mul, ← ZMod.natCast_mod]
    simp only [← p_25519_eq, hinv, Nat.cast_one]
  rw [div_eq_mul_inv, inv_eq_of_mul_eq_one_right hmul, ← Nat.cast_mul,
    ZMod.val_natCast, p_25519_eq]

/-- `X * Z⁻¹` in `ZMod p` depends only on the value of `p`. -/
theorem val_mul_inv_congr {p q : Nat} (h : p = q) (X Z : Int) :
    ((X : ZMod p) * (Z : ZMod p)⁻¹).val = ((X : ZMod q) * (Z : ZMod q)⁻¹).val := by
  subst h
  rfl

end rind.spec.hol

namespace rind.spec

/-- Rind's X25519 is RFC 7748's ladder with conditional swaps on all 255 bits of
the clamped scalar. -/
theorem rfcx25519_eq_ladder (k u : Nat) :
    rfcx25519 k u = (montgomery.XZ.ladder 121665 255 (montgomery.clamp k)
      ((u % 2 ^ 255 : Nat) : ZMod p25519)).val := by
  have hxz := hol.ladderXZ_eq ((u % 2 ^ 255 : Nat) : Int) (montgomery.two_pow_254_le_clamp k)
    (montgomery.clamp_lt k)
  rw [Int.cast_natCast] at hxz
  rw [montgomery.XZ.ladder, hxz, montgomery.clamp_eq]
  simp only [rfcx25519]
  generalize (hol.x25519_ladder (2 ^ 254 + (k % 2 ^ 254 - k % 8)) (((u % 2 ^ 255 : Nat) : Int), 1)).1 = P
  obtain ⟨X, Z⟩ := P
  simp only [hol.toXZ, montgomery.XZ.toU, div_eq_mul_inv]
  exact hol.val_mul_inv_congr hol.p_25519_eq X Z

end rind.spec

namespace rind.spec.hol

open montgomery

local notation "F" => ZMod p25519

/-- `purex25519` is RFC 7748's ladder for every scalar whose top
bit is bit 254, as every clamped one is. -/
theorem purex25519_eq {n : Nat} (hn : 2 ^ 254 ≤ n) (hn' : n < 2 ^ 255) (q : Nat) :
    purex25519 n q = (XZ.ladder 121665 255 n (q : F)).val := by
  by_cases hq : q % p_25519 = 0
  · have : (q : F) = 0 := by
      rw [ZMod.natCast_eq_zero_iff, ← p_25519_eq]
      exact Nat.dvd_of_mod_eq_zero hq
    rw [purex25519, this, XZ.ladder_zero, ZMod.val_zero]
    simp only [hq, ↓reduceIte]
  have hxz := ladderXZ_eq (q : Int) hn hn'
  rw [Int.cast_natCast] at hxz
  rw [purex25519, XZ.ladder, hxz]
  simp only [hq, ↓reduceIte]
  exact div_eq _ _

/-- Rind's X25519 is HOL Light's `rfcx25519` on every scalar and coordinate. -/
theorem rfcx25519_eq (k u : Nat) : rind.spec.rfcx25519 k u = rind.spec.hol.rfcx25519 k u := by
  rw [rind.spec.rfcx25519_eq_ladder, rfcx25519, ← montgomery.clamp_eq,
    purex25519_eq (montgomery.two_pow_254_le_clamp k) (montgomery.clamp_lt k)]

end rind.spec.hol
