module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Poly1305Limbs
public import Mathlib.Data.ZMod.Basic
@[expose] public section

open rind.spec

/-!
# Poly1305 in four interleaved lanes of 26-bit limbs

The arithmetic of `low::generic::poly1305_simd` and of the AVX2 and NEON
kernels it runs, over natural numbers and independent of any translation.

A lane holds an accumulator in five radix-`2^26` limbs, `limbs26`. Four
lanes absorb 64 bytes at a time, each multiplied by `r^4` and added to its own
block (`absorb`). `horner` folds the lanes into one accumulator, and the
invariant is that it equals RFC 8439's accumulator over the blocks absorbed so
far, modulo `p` (`horner_absorb`, `horner_absorbAll`). No count of the blocks
appears in it.
-/

namespace rind.spec.poly1305

/-- Five radix-`2^26` limbs as a number. -/
def limbs26 (a0 a1 a2 a3 a4 : Nat) : Nat :=
  a0 + 2 ^ 26 * a1 + 2 ^ 52 * a2 + 2 ^ 78 * a3 + 2 ^ 104 * a4

/-- The schoolbook product's five columns, each term at or above `2^130`
folded back as five times itself, are the product modulo `p`. -/
theorem limbs26_mul (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Nat) :
    limbs26 (a0 * b0 + 5 * (a1 * b4) + 5 * (a2 * b3) + 5 * (a3 * b2) + 5 * (a4 * b1))
      (a0 * b1 + a1 * b0 + 5 * (a2 * b4) + 5 * (a3 * b3) + 5 * (a4 * b2))
      (a0 * b2 + a1 * b1 + a2 * b0 + 5 * (a3 * b4) + 5 * (a4 * b3))
      (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + 5 * (a4 * b4))
      (a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0) ≡
      limbs26 a0 a1 a2 a3 a4 * limbs26 b0 b1 b2 b3 b4 [MOD p] := by
  have e : limbs26 a0 a1 a2 a3 a4 * limbs26 b0 b1 b2 b3 b4 =
      limbs26 (a0 * b0 + 5 * (a1 * b4) + 5 * (a2 * b3) + 5 * (a3 * b2) + 5 * (a4 * b1))
        (a0 * b1 + a1 * b0 + 5 * (a2 * b4) + 5 * (a3 * b3) + 5 * (a4 * b2))
        (a0 * b2 + a1 * b1 + a2 * b0 + 5 * (a3 * b4) + 5 * (a4 * b3))
        (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + 5 * (a4 * b4))
        (a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0) +
      p * (a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1 + 2 ^ 26 * (a2 * b4 + a3 * b3 + a4 * b2) +
        2 ^ 52 * (a3 * b4 + a4 * b3) + 2 ^ 78 * (a4 * b4)) := by
    simp only [limbs26, p]
    norm_num
    ring
  rw [e]
  exact (Nat.add_mul_mod_self_left _ _ _).symm

/-- Columns as additions leave them. -/
theorem limbs26_add (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Nat) :
    limbs26 (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) (a4 + b4) =
      limbs26 a0 a1 a2 a3 a4 + limbs26 b0 b1 b2 b3 b4 := by
  simp only [limbs26]; ring

/-- `mul26`'s carries: one sweep over the columns, then a second and the
carry out of limb 4 into limbs 0 and 1. The result is the columns' value
modulo `p`, every limb below `2^26`: the last sweep carries out of limb 4 only
if limb 1 has just wrapped. -/
theorem carry_canonical (d0 d1 d2 d3 d4 : Nat) (hd0 : d0 < 2 ^ 57) (hd1 : d1 < 2 ^ 57)
    (hd2 : d2 < 2 ^ 57) (hd3 : d3 < 2 ^ 57) (hd4 : d4 < 5 * 2 ^ 52) :
    let e1 := d1 + d0 / 2 ^ 26
    let e2 := d2 + e1 / 2 ^ 26
    let e3 := d3 + e2 / 2 ^ 26
    let e4 := d4 + e3 / 2 ^ 26
    let f0 := d0 % 2 ^ 26 + e4 / 2 ^ 26 * 5
    let f1 := e1 % 2 ^ 26 + f0 / 2 ^ 26
    let f2 := e2 % 2 ^ 26 + f1 / 2 ^ 26
    let f3 := e3 % 2 ^ 26 + f2 / 2 ^ 26
    let f4 := e4 % 2 ^ 26 + f3 / 2 ^ 26
    let g0 := f0 % 2 ^ 26 + f4 / 2 ^ 26 * 5
    let g1 := f1 % 2 ^ 26 + g0 / 2 ^ 26
    e1 < 2 ^ 64 ∧ e2 < 2 ^ 64 ∧ e3 < 2 ^ 64 ∧ e4 < 2 ^ 64 ∧ f0 < 2 ^ 64 ∧ f1 < 2 ^ 64 ∧
      g1 < 2 ^ 26 ∧
      limbs26 (g0 % 2 ^ 26) g1 (f2 % 2 ^ 26) (f3 % 2 ^ 26) (f4 % 2 ^ 26) ≡
        limbs26 d0 d1 d2 d3 d4 [MOD p] := by
  simp only [limbs26, Nat.ModEq, p]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Every limb of a lane between the kernels' steps. -/
def Loose26 (a0 a1 a2 a3 a4 : Nat) : Prop :=
  a0 < 2 ^ 26 + 64 ∧ a1 < 2 ^ 26 + 64 ∧ a2 < 2 ^ 26 + 64 ∧ a3 < 2 ^ 26 + 64 ∧ a4 < 2 ^ 26 + 64

/-- Every limb of a key power or of a message block. -/
def Tight26 (a0 a1 a2 a3 a4 : Nat) : Prop :=
  a0 < 2 ^ 26 ∧ a1 < 2 ^ 26 ∧ a2 < 2 ^ 26 ∧ a3 < 2 ^ 26 ∧ a4 < 2 ^ 26

theorem Tight26.loose {a0 a1 a2 a3 a4 : Nat} (h : Tight26 a0 a1 a2 a3 a4) : Loose26 a0 a1 a2 a3 a4 := by
  unfold Tight26 at h; unfold Loose26; omega

/-- The kernels' carries: two chains in parallel, `0 → 1 → 2 → 3 → 4` and
`3 → 4 → 0 → 1`. The result is the columns' value modulo `p` and each limb is
loose, so it fits the 32 bits a multiply or a store reads. -/
theorem carry_loose (d0 d1 d2 d3 d4 : Nat) (hd0 : d0 < 2 ^ 58) (hd1 : d1 < 2 ^ 58)
    (hd2 : d2 < 27 * 2 ^ 52) (hd3 : d3 < 2 ^ 58) (hd4 : d4 < 11 * 2 ^ 52) :
    let e1 := d1 + d0 / 2 ^ 26
    let e4 := d4 + d3 / 2 ^ 26
    let e2 := d2 + e1 / 2 ^ 26
    let f0 := d0 % 2 ^ 26 + 5 * (e4 / 2 ^ 26)
    let f3 := d3 % 2 ^ 26 + e2 / 2 ^ 26
    let g1 := e1 % 2 ^ 26 + f0 / 2 ^ 26
    let g4 := e4 % 2 ^ 26 + f3 / 2 ^ 26
    e1 < 2 ^ 64 ∧ e4 < 2 ^ 64 ∧ e2 < 2 ^ 64 ∧ f0 < 2 ^ 64 ∧ f3 < 2 ^ 64 ∧
      Loose26 (f0 % 2 ^ 26) g1 (e2 % 2 ^ 26) (f3 % 2 ^ 26) g4 ∧
      limbs26 (f0 % 2 ^ 26) g1 (e2 % 2 ^ 26) (f3 % 2 ^ 26) g4 ≡ limbs26 d0 d1 d2 d3 d4 [MOD p] := by
  simp only [limbs26, Nat.ModEq, p, Loose26]
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> omega

/-- A 16-byte block's two words cut into limbs, with the bit above it. -/
theorem block_limbs (lo hi : Nat) (hl : lo < 2 ^ 64) (hh : hi < 2 ^ 64) :
    Tight26 (lo % 2 ^ 26) (lo / 2 ^ 26 % 2 ^ 26) (lo / 2 ^ 52 + hi % 2 ^ 14 * 2 ^ 12)
        (hi / 2 ^ 14 % 2 ^ 26) (hi / 2 ^ 40 + 2 ^ 24) ∧
      limbs26 (lo % 2 ^ 26) (lo / 2 ^ 26 % 2 ^ 26) (lo / 2 ^ 52 + hi % 2 ^ 14 * 2 ^ 12)
        (hi / 2 ^ 14 % 2 ^ 26) (hi / 2 ^ 40 + 2 ^ 24) = lo + 2 ^ 64 * hi + 2 ^ 128 := by
  simp only [Tight26, limbs26]
  omega

/-! ## Lanes -/

/-- Block `j` of 64 bytes, with the bit above it. -/
def quadBlock (x : List (BitVec 8)) (j : Nat) : Nat := leNum ((x.drop (16 * j)).take 16) + 2 ^ 128

/-- The four lanes `l`, each times `R` and plus its block of `x`. -/
def absorb (R : Nat) (l : Nat → Nat) (x : List (BitVec 8)) : Nat → Nat :=
  fun j => l j * R + quadBlock x j

/-- The four lanes folded into one accumulator by Horner's rule. -/
def horner (r : Nat) (l : Nat → Nat) : Nat := (((l 0 * r + l 1) * r + l 2) * r + l 3) * r

theorem absorb_congr {R : Nat} {l l' : Nat → Nat} (x : List (BitVec 8))
    (h : ∀ j < 4, l j ≡ l' j [MOD p]) : ∀ j < 4, absorb R l x j ≡ absorb R l' x j [MOD p] :=
  fun j hj => ((h j hj).mul_right R).add_right _

theorem horner_congr {r : Nat} {l l' : Nat → Nat} (h : ∀ j < 4, l j ≡ l' j [MOD p]) :
    horner r l ≡ horner r l' [MOD p] := by
  unfold horner
  exact ((((((h 0 (by omega)).mul_right r).add (h 1 (by omega))).mul_right r).add
    (h 2 (by omega))).mul_right r |>.add (h 3 (by omega))).mul_right r

/-- Four blocks in RFC 8439's accumulator, as a polynomial in `r`. -/
theorem padBlocks_quad (r a : Nat) (x : List (BitVec 8)) (hx : x.length = 64) :
    ((padBlocks r a x : Nat) : ZMod p) =
      (((a + quadBlock x 0) * r + quadBlock x 1) * r + quadBlock x 2) * r * r + quadBlock x 3 * r := by
  have ne (n : Nat) (hn : n < 64) : x.drop n ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  rw [padBlocks_of_ne_nil _ _ (by simpa using ne 0 (by omega)),
    padBlocks_of_ne_nil _ _ (ne 16 (by omega)), List.drop_drop,
    padBlocks_of_ne_nil _ _ (ne (16 + 16) (by omega)), List.drop_drop,
    padBlocks_of_ne_nil _ _ (ne (16 + 16 + 16) (by omega)), List.drop_drop,
    List.drop_eq_nil_of_le (show x.length ≤ 16 + 16 + 16 + 16 by omega), padBlocks_nil]
  simp only [quadBlock, Nat.mul_zero, List.drop_zero, Nat.mul_one, show 16 * 2 = 16 + 16 from rfl,
    show 16 * 3 = 16 + 16 + 16 from rfl, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add]
  ring

/-- The first four blocks, the running accumulator `a` added to the first,
start the lanes. -/
theorem horner_init (r a : Nat) (l : Nat → Nat) (x : List (BitVec 8)) (hx : x.length = 64)
    (h0 : l 0 ≡ a + quadBlock x 0 [MOD p]) (h : ∀ j < 4, j ≠ 0 → l j ≡ quadBlock x j [MOD p]) :
    horner r l ≡ padBlocks r a x [MOD p] := by
  have e0 := (ZMod.natCast_eq_natCast_iff _ _ _).2 h0
  have e1 := (ZMod.natCast_eq_natCast_iff _ _ _).2 (h 1 (by omega) (by omega))
  have e2 := (ZMod.natCast_eq_natCast_iff _ _ _).2 (h 2 (by omega) (by omega))
  have e3 := (ZMod.natCast_eq_natCast_iff _ _ _).2 (h 3 (by omega) (by omega))
  apply (ZMod.natCast_eq_natCast_iff _ _ _).1
  rw [padBlocks_quad r a x hx]
  simp only [horner, Nat.cast_mul, Nat.cast_add] at e0 ⊢
  rw [e0, e1, e2, e3]
  ring

/-- Absorbing four blocks with `r^4` steps the folded accumulator over them. -/
theorem horner_absorb (r R a : Nat) (l : Nat → Nat) (x : List (BitVec 8)) (hx : x.length = 64)
    (hR : R ≡ r ^ 4 [MOD p]) (h : horner r l ≡ a [MOD p]) :
    horner r (absorb R l x) ≡ padBlocks r a x [MOD p] := by
  have eR := (ZMod.natCast_eq_natCast_iff _ _ _).2 hR
  have ea := (ZMod.natCast_eq_natCast_iff _ _ _).2 h
  apply (ZMod.natCast_eq_natCast_iff _ _ _).1
  rw [padBlocks_quad r a x hx, ← ea]
  simp only [horner, absorb, Nat.cast_mul, Nat.cast_add, Nat.cast_pow] at eR ⊢
  rw [eR]
  ring

/-- The lanes after each 64 bytes of `xs`. -/
def absorbAll (R : Nat) (l : Nat → Nat) (xs : List (List (BitVec 8))) : Nat → Nat :=
  xs.foldl (absorb R) l

theorem absorbAll_congr {R : Nat} (xs : List (List (BitVec 8))) {l l' : Nat → Nat}
    (h : ∀ j < 4, l j ≡ l' j [MOD p]) : ∀ j < 4, absorbAll R l xs j ≡ absorbAll R l' xs j [MOD p] := by
  induction xs generalizing l l' with
  | nil => exact h
  | cons x xs ih => exact ih (absorb_congr x h)

theorem horner_absorbAll (r R : Nat) (hR : R ≡ r ^ 4 [MOD p]) (xs : List (List (BitVec 8)))
    (hx : ∀ x ∈ xs, x.length = 64) (a : Nat) (l : Nat → Nat) (h : horner r l ≡ a [MOD p]) :
    horner r (absorbAll R l xs) ≡ padBlocks r a xs.flatten [MOD p] := by
  induction xs generalizing a l with
  | nil => simpa [absorbAll] using h
  | cons x xs ih =>
    have hl : x.length = 64 := hx x (by simp)
    rw [List.flatten_cons, padBlocks_append r 4 a x xs.flatten (by omega)]
    exact ih (fun y hy => hx y (by simp [hy])) _ _ (horner_absorb r R a l x hl hR h)

/-- The fused eight-block step is two four-block steps. -/
theorem absorb_fused {R R' : Nat} (hR : R' ≡ R * R [MOD p]) (l : Nat → Nat) (x y : List (BitVec 8))
    (j : Nat) : l j * R' + quadBlock x j * R + quadBlock y j ≡ absorb R (absorb R l x) y j [MOD p] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).1
  have := (ZMod.natCast_eq_natCast_iff _ _ _).2 hR
  simp only [absorb, Nat.cast_mul, Nat.cast_add] at this ⊢
  rw [this]
  ring

/-- `horner` a lane at a time, as the scalar fold runs it from zero. -/
def hornerTo (r : Nat) (l : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (hornerTo r l n + l n) * r

theorem hornerTo_four (r : Nat) (l : Nat → Nat) : hornerTo r l 4 = horner r l := by
  simp [hornerTo, horner]

/-! ## One lane's limbs -/

/-- The value of limbs `a 0` to `a 4`. -/
def value (a : Nat → Nat) : Nat := limbs26 (a 0) (a 1) (a 2) (a 3) (a 4)

/-- `Loose26` of limbs `a 0` to `a 4`. -/
def Loose (a : Nat → Nat) : Prop := ∀ i < 5, a i < 2 ^ 26 + 64

/-- `Tight26` of limbs `a 0` to `a 4`. -/
def Tight (a : Nat → Nat) : Prop := ∀ i < 5, a i < 2 ^ 26

theorem Tight.to_loose {a : Nat → Nat} (h : Tight a) : Loose a := fun i hi => by have := h i hi; omega

/-- Only the five limbs matter. -/
theorem value_congr {a b : Nat → Nat} (h : ∀ i < 5, a i = b i) : value a = value b := by
  simp only [value, h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega)]

/-- Limbs given one by one. -/
def five (a0 a1 a2 a3 a4 : Nat) : Nat → Nat
  | 0 => a0
  | 1 => a1
  | 2 => a2
  | 3 => a3
  | _ => a4

/-- The schoolbook product's columns, in the order the kernels add their
terms, with `b`'s limbs already multiplied by five where the term folds back. -/
def col (a b : Nat → Nat) : Nat → Nat
  | 0 => a 0 * b 0 + a 1 * (5 * b 4) + a 2 * (5 * b 3) + a 3 * (5 * b 2) + a 4 * (5 * b 1)
  | 1 => a 0 * b 1 + a 1 * b 0 + a 2 * (5 * b 4) + a 3 * (5 * b 3) + a 4 * (5 * b 2)
  | 2 => a 0 * b 2 + a 1 * b 1 + a 2 * b 0 + a 3 * (5 * b 4) + a 4 * (5 * b 3)
  | 3 => a 0 * b 3 + a 1 * b 2 + a 2 * b 1 + a 3 * b 0 + a 4 * (5 * b 4)
  | _ => a 0 * b 4 + a 1 * b 3 + a 2 * b 2 + a 3 * b 1 + a 4 * b 0

theorem value_col (a b : Nat → Nat) : value (col a b) ≡ value a * value b [MOD p] := by
  have := limbs26_mul (a 0) (a 1) (a 2) (a 3) (a 4) (b 0) (b 1) (b 2) (b 3) (b 4)
  simpa only [value, col, Nat.mul_left_comm _ 5] using this

/-- The largest product of a limb below `A` and one below `2^26`, as many
times as each column counts it. -/
theorem col_le (A : Nat) (a b : Nat → Nat) (ha : ∀ i < 5, a i ≤ A) (hb : Tight b) :
    col a b 0 ≤ 21 * (A * (2 ^ 26 - 1)) ∧ col a b 1 ≤ 17 * (A * (2 ^ 26 - 1)) ∧
      col a b 2 ≤ 13 * (A * (2 ^ 26 - 1)) ∧ col a b 3 ≤ 9 * (A * (2 ^ 26 - 1)) ∧
      col a b 4 ≤ 5 * (A * (2 ^ 26 - 1)) := by
  have m (i j : Nat) (hi : i < 5) (hj : j < 5) : a i * b j ≤ A * (2 ^ 26 - 1) :=
    Nat.mul_le_mul (ha i hi) (by have := hb j hj; omega)
  have := m 0 0 (by omega) (by omega); have := m 0 1 (by omega) (by omega)
  have := m 0 2 (by omega) (by omega); have := m 0 3 (by omega) (by omega)
  have := m 0 4 (by omega) (by omega); have := m 1 0 (by omega) (by omega)
  have := m 1 1 (by omega) (by omega); have := m 1 2 (by omega) (by omega)
  have := m 1 3 (by omega) (by omega); have := m 1 4 (by omega) (by omega)
  have := m 2 0 (by omega) (by omega); have := m 2 1 (by omega) (by omega)
  have := m 2 2 (by omega) (by omega); have := m 2 3 (by omega) (by omega)
  have := m 2 4 (by omega) (by omega); have := m 3 0 (by omega) (by omega)
  have := m 3 1 (by omega) (by omega); have := m 3 2 (by omega) (by omega)
  have := m 3 3 (by omega) (by omega); have := m 3 4 (by omega) (by omega)
  have := m 4 0 (by omega) (by omega); have := m 4 1 (by omega) (by omega)
  have := m 4 2 (by omega) (by omega); have := m 4 3 (by omega) (by omega)
  have := m 4 4 (by omega) (by omega)
  generalize A * (2 ^ 26 - 1) = B at *
  simp only [col, Nat.mul_left_comm _ 5]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- The kernels' carries of columns `d`, as `carry_loose` states them. -/
def carry (d : Nat → Nat) : Nat → Nat :=
  let e1 := d 1 + d 0 / 2 ^ 26
  let e4 := d 4 + d 3 / 2 ^ 26
  let e2 := d 2 + e1 / 2 ^ 26
  let f0 := d 0 % 2 ^ 26 + 5 * (e4 / 2 ^ 26)
  let f3 := d 3 % 2 ^ 26 + e2 / 2 ^ 26
  five (f0 % 2 ^ 26) (e1 % 2 ^ 26 + f0 / 2 ^ 26) (e2 % 2 ^ 26) (f3 % 2 ^ 26) (e4 % 2 ^ 26 + f3 / 2 ^ 26)

/-- Columns the kernels' carries take without wrapping. -/
def Cols (d : Nat → Nat) : Prop :=
  d 0 < 2 ^ 58 ∧ d 1 < 2 ^ 58 ∧ d 2 < 27 * 2 ^ 52 ∧ d 3 < 2 ^ 58 ∧ d 4 < 11 * 2 ^ 52

theorem carry_spec {d : Nat → Nat} (h : Cols d) : Loose (carry d) ∧ value (carry d) ≡ value d [MOD p] := by
  obtain ⟨-, -, -, -, -, ⟨l0, l1, l2, l3, l4⟩, hv⟩ := carry_loose _ _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  refine ⟨?_, hv⟩
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
  · exact l0
  · exact l1
  · exact l2
  · exact l3
  · exact l4

theorem value_add (a b : Nat → Nat) : value (fun i => a i + b i) = value a + value b :=
  limbs26_add _ _ _ _ _ _ _ _ _ _

/-- The fused step's columns, `a · b + m · c + n`. -/
theorem fused_cols {a b m c n : Nat → Nat} (ha : Loose a) (hb : Tight b) (hm : Tight m) (hc : Tight c)
    (hn : Tight n) :
    Cols (fun i => col a b i + col m c i + n i) ∧
      value (fun i => col a b i + col m c i + n i) ≡ value a * value b + value m * value c + value n [MOD p] := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := col_le (2 ^ 26 + 63) a b (fun i hi => by have := ha i hi; omega) hb
  obtain ⟨m0, m1, m2, m3, m4⟩ := col_le (2 ^ 26 - 1) m c (fun i hi => by have := hm i hi; omega) hc
  have := hn 0 (by omega); have := hn 1 (by omega); have := hn 2 (by omega)
  have := hn 3 (by omega); have := hn 4 (by omega)
  refine ⟨?_, ?_⟩
  · simp only [Cols]
    norm_num at *
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · rw [value_add (fun i => col a b i + col m c i) n, value_add]
    exact ((value_col a b).add (value_col m c)).add_right _

/-- The four-block step's columns, `a · b + n`. -/
theorem single_cols {a b n : Nat → Nat} (ha : Loose a) (hb : Tight b) (hn : Tight n) :
    Cols (fun i => col a b i + n i) ∧
      value (fun i => col a b i + n i) ≡ value a * value b + value n [MOD p] := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := col_le (2 ^ 26 + 63) a b (fun i hi => by have := ha i hi; omega) hb
  have := hn 0 (by omega); have := hn 1 (by omega); have := hn 2 (by omega)
  have := hn 3 (by omega); have := hn 4 (by omega)
  refine ⟨?_, ?_⟩
  · simp only [Cols]
    norm_num at *
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · rw [value_add]
    exact (value_col a b).add_right _

/-- Block `j` of 64 bytes cut into limbs from its two words. -/
def blockLimbs (x : List (BitVec 8)) (j : Nat) : Nat → Nat :=
  let lo := leNum ((x.drop (16 * j)).take 8)
  let hi := leNum ((x.drop (16 * j + 8)).take 8)
  five (lo % 2 ^ 26) (lo / 2 ^ 26 % 2 ^ 26) (lo / 2 ^ 52 + hi % 2 ^ 14 * 2 ^ 12)
    (hi / 2 ^ 14 % 2 ^ 26) (hi / 2 ^ 40 + 2 ^ 24)

theorem leNum_take8_lt (l : List (BitVec 8)) : leNum (l.take 8) < 2 ^ 64 := by
  refine lt_of_lt_of_le (leNum_lt _) ?_
  calc 256 ^ (l.take 8).length ≤ 256 ^ 8 := Nat.pow_le_pow_right (by norm_num) (by simp)
    _ = 2 ^ 64 := by norm_num

theorem blockLimbs_spec (x : List (BitVec 8)) (j : Nat) (hx : 16 * j + 16 ≤ x.length) :
    Tight (blockLimbs x j) ∧ value (blockLimbs x j) = quadBlock x j := by
  obtain ⟨⟨t0, t1, t2, t3, t4⟩, hv⟩ := block_limbs (leNum ((x.drop (16 * j)).take 8))
    (leNum ((x.drop (16 * j + 8)).take 8)) (leNum_take8_lt _) (leNum_take8_lt _)
  refine ⟨?_, ?_⟩
  · intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
    · exact t0
    · exact t1
    · exact t2
    · exact t3
    · exact t4
  · refine Eq.trans hv ?_
    have e : (x.drop (16 * j)).take 16 = (x.drop (16 * j)).take 8 ++ (x.drop (16 * j + 8)).take 8 := by
      rw [show (16 : Nat) = 8 + 8 from rfl, List.take_add, List.drop_drop]
    have hl : ((x.drop (16 * j)).take 8).length = 8 := by simp; omega
    rw [quadBlock, e, leNum_append, hl]
    norm_num

/-- The middle limb, across the two words. -/
theorem or_middle (lo hi : Nat) (hl : lo < 2 ^ 64) :
    (lo / 2 ^ 52 ||| hi * 2 ^ 12 % 2 ^ 64) % 2 ^ 26 = lo / 2 ^ 52 + hi % 2 ^ 14 * 2 ^ 12 := by
  rw [show hi * 2 ^ 12 % 2 ^ 64 = (hi % 2 ^ 52) <<< 12 by rw [Nat.shiftLeft_eq]; omega, Nat.or_comm,
    ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]
  omega

/-- The bit above a block, in its top limb. -/
theorem or_hibit (x : Nat) (h : x < 2 ^ 24) : x ||| 2 ^ 24 = x + 2 ^ 24 := by
  rw [show (2 : Nat) ^ 24 = 1 <<< 24 by norm_num, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt h, Nat.add_comm]

/-- Only the first 64 bytes make the four blocks. -/
theorem quadBlock_take (x : List (BitVec 8)) {j : Nat} (hj : j < 4) : quadBlock (x.take 64) j = quadBlock x j := by
  rw [quadBlock, quadBlock, List.drop_take, List.take_take, show min 16 (64 - 16 * j) = 16 by omega]

/-- A block's limbs from the four bytes over each, as `init_4lanes` reads them. -/
theorem read_limbs (b : List (BitVec 8)) (hb : b.length = 16) :
    Tight26 (leNum (b.take 4) % 2 ^ 26) (leNum ((b.drop 3).take 4) / 2 ^ 2 % 2 ^ 26)
        (leNum ((b.drop 6).take 4) / 2 ^ 4 % 2 ^ 26) (leNum ((b.drop 9).take 4) / 2 ^ 6 % 2 ^ 26)
        (leNum ((b.drop 12).take 4) / 2 ^ 8 + 2 ^ 24) ∧
      limbs26 (leNum (b.take 4) % 2 ^ 26) (leNum ((b.drop 3).take 4) / 2 ^ 2 % 2 ^ 26)
        (leNum ((b.drop 6).take 4) / 2 ^ 4 % 2 ^ 26) (leNum ((b.drop 9).take 4) / 2 ^ 6 % 2 ^ 26)
        (leNum ((b.drop 12).take 4) / 2 ^ 8 + 2 ^ 24) = leNum b + 2 ^ 128 := by
  match b, hb with
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15], _ =>
    have := b0.isLt; have := b1.isLt; have := b2.isLt; have := b3.isLt
    have := b4.isLt; have := b5.isLt; have := b6.isLt; have := b7.isLt
    have := b8.isLt; have := b9.isLt; have := b10.isLt; have := b11.isLt
    have := b12.isLt; have := b13.isLt; have := b14.isLt; have := b15.isLt
    simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero, leNum_cons,
      show leNum [] = 0 from rfl, Tight26, limbs26]
    omega

/-! ## What each target's kernel proof shares -/

theorem cases4 {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i < 4, P i := by
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> assumption

theorem cases5 {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) : ∀ i < 5, P i := by
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;> assumption

theorem col_lt {a b : Nat → Nat} (ha : Loose a) (hb : Tight b) : ∀ i < 5, col a b i < 2 ^ 58 := by
  obtain ⟨c0, c1, c2, c3, c4⟩ := col_le (2 ^ 26 + 63) a b (fun i hi => by have := ha i hi; omega) hb
  norm_num at c0 c1 c2 c3 c4
  apply cases5 <;> omega

theorem carry_congr {d e : Nat → Nat} (h : ∀ i < 5, d i = e i) : carry d = carry e := by
  simp only [carry, h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega)]

theorem Cols_congr {d e : Nat → Nat} (h : ∀ i < 5, d i = e i) (he : Cols e) : Cols d := by
  simpa only [Cols, h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega)] using he

/-! ## A message's last block -/

/-- RFC 8439's tag of any message: `padBlocks` over its whole blocks, then the
last `t` bytes, fewer than 16, with a one byte after them, plus `s`. -/
theorem mac_tail (key x t : List (BitVec 8)) (hx : x.length % 16 = 0) (ht : t.length < 16) (hne : t ≠ []) :
    mac key (x ++ t) =
      (BitVec.ofNat 128 ((padBlocks (clamp (leNum (key.take 16))) 0 x + leNum t + 2 ^ (8 * t.length)) *
        clamp (leNum (key.take 16)) % p + leNum (key.drop 16))).toLEBytes := by
  have hn : x.length = 16 * (x.length / 16) := by omega
  have h0 : 0 < t.length := List.length_pos_of_ne_nil hne
  unfold mac
  simp only []
  rw [show ((x ++ t).length + 15) / 16 = x.length / 16 + 1 by simp only [List.length_append]; omega,
    List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← hn,
    List.drop_left, List.take_of_length_le (by omega : t.length ≤ 16)]
  have hf : (List.range (x.length / 16)).foldl (fun a i =>
      (a + leNum (((x ++ t).drop (16 * i)).take 16) + 2 ^ (8 * (((x ++ t).drop (16 * i)).take 16).length)) *
        clamp (leNum (key.take 16)) % p) 0 = padBlocks (clamp (leNum (key.take 16))) 0 x := by
    rw [← List.take_length (l := x), hn, ← fold_padBlocks _ x _ hn _ le_rfl, ← hn, List.take_length]
    apply List.foldl_ext
    intro a i hi
    have : i < x.length / 16 := List.mem_range.1 hi
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
  rw [hf]

end rind.spec.poly1305
