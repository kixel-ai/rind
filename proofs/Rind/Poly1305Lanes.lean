module
public import Std
@[expose] public section

/-!
# The radix-2²⁶ arithmetic shared by AVX2 and NEON Poly1305

A lane has five coefficients. During a multiply they are wide sums. At a
loop boundary only limbs 1 and 4 can still have carries, because the two
carry chains stop there. We keep the exact multiple of 2¹³⁰ − 5 discarded
by each operation, so the equalities compose before taking a remainder.
-/

namespace rind.spec.poly1305.simd

abbrev B : Nat := 2 ^ 26

structure Lane where
  x0 : Nat
  x1 : Nat
  x2 : Nat
  x3 : Nat
  x4 : Nat

def Lane.value (x : Lane) : Nat :=
  x.x0 + B * x.x1 + B ^ 2 * x.x2 + B ^ 3 * x.x3 + B ^ 4 * x.x4

/-- A key power or an unpacked message block. -/
def Lane.tight (x : Lane) : Prop :=
  x.x0 < B ∧ x.x1 < B ∧ x.x2 < B ∧ x.x3 < B ∧ x.x4 < B

/-- The loop invariant, including the carries left by the parallel reduction. -/
def Lane.bounded (x : Lane) : Prop :=
  x.x0 < B ∧ x.x1 < B + 52 ∧ x.x2 < B ∧ x.x3 < B ∧ x.x4 < B + 28

theorem tight_bounded {x : Lane} (h : x.tight) : x.bounded := by
  simp only [Lane.tight, Lane.bounded] at *
  omega

theorem bounded_fits {x : Lane} (h : x.bounded) :
    x.x0 < 2 ^ 27 ∧ x.x1 < 2 ^ 27 ∧ x.x2 < 2 ^ 27 ∧ x.x3 < 2 ^ 27 ∧ x.x4 < 2 ^ 27 := by
  simp only [Lane.bounded, B] at *
  omega

theorem prescale_fits {x : Lane} (h : x.tight) :
    5 * x.x1 < 2 ^ 29 ∧ 5 * x.x2 < 2 ^ 29 ∧ 5 * x.x3 < 2 ^ 29 ∧ 5 * x.x4 < 2 ^ 29 := by
  simp only [Lane.tight, B] at *
  omega

/-- The schoolbook product, with the factors above degree four folded by
B⁵ ≡ 5. Both SIMD kernels precompute the four scaled coefficients of y. -/
def Lane.mul (x y : Lane) : Lane :=
  ⟨x.x0 * y.x0 + x.x1 * (5 * y.x4) + x.x2 * (5 * y.x3) + x.x3 * (5 * y.x2) + x.x4 * (5 * y.x1),
   x.x0 * y.x1 + x.x1 * y.x0 + x.x2 * (5 * y.x4) + x.x3 * (5 * y.x3) + x.x4 * (5 * y.x2),
   x.x0 * y.x2 + x.x1 * y.x1 + x.x2 * y.x0 + x.x3 * (5 * y.x4) + x.x4 * (5 * y.x3),
   x.x0 * y.x3 + x.x1 * y.x2 + x.x2 * y.x1 + x.x3 * y.x0 + x.x4 * (5 * y.x4),
   x.x0 * y.x4 + x.x1 * y.x3 + x.x2 * y.x2 + x.x3 * y.x1 + x.x4 * y.x0⟩

theorem mul_value (x y : Lane) :
    x.value * y.value = (x.mul y).value + (2 ^ 130 - 5) *
      ((x.x1 * y.x4 + x.x2 * y.x3 + x.x3 * y.x2 + x.x4 * y.x1) +
       B * (x.x2 * y.x4 + x.x3 * y.x3 + x.x4 * y.x2) +
       B ^ 2 * (x.x3 * y.x4 + x.x4 * y.x3) + B ^ 3 * (x.x4 * y.x4)) := by
  simp only [Lane.value, Lane.mul, B, Nat.reducePow, Nat.reduceSub]
  grind only

def Lane.add (x y : Lane) : Lane :=
  ⟨x.x0 + y.x0, x.x1 + y.x1, x.x2 + y.x2, x.x3 + y.x3, x.x4 + y.x4⟩

theorem add_value (x y : Lane) : (x.add y).value = x.value + y.value := by
  simp only [Lane.value, Lane.add, B]
  omega

/-- The weights are the sums of the five coefficients (1 or 5) in each
schoolbook row. Each product is at most (B + 51) * (B - 1), even in the
accumulator. Allow two products and a final message limb in every row. -/
def Lane.wide (d : Lane) : Prop :=
  let t := 2 * ((B + 51) * (B - 1))
  d.x0 < 21 * t + B ∧ d.x1 < 17 * t + B ∧ d.x2 < 13 * t + B ∧
    d.x3 < 9 * t + B ∧ d.x4 < 5 * t + B

private def ProductBound (d : Lane) (t : Nat) : Prop :=
  d.x0 ≤ 21 * t ∧ d.x1 ≤ 17 * t ∧ d.x2 ≤ 13 * t ∧ d.x3 ≤ 9 * t ∧ d.x4 ≤ 5 * t

private def fill (n : Nat) : Lane := ⟨n, n, n, n, n⟩

private theorem mul_bound {x y : Lane} {n : Nat} (hx : x.x0 ≤ n ∧ x.x1 ≤ n ∧
    x.x2 ≤ n ∧ x.x3 ≤ n ∧ x.x4 ≤ n) (hy : y.tight) :
    ProductBound (x.mul y) (n * (B - 1)) := by
  have h : ProductBound ((fill n).mul (fill (B - 1))) (n * (B - 1)) := by
    simp only [ProductBound, fill, Lane.mul, B, Nat.reducePow, Nat.reduceSub]
    omega
  unfold Lane.tight at hy
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  refine ⟨Nat.le_trans ?_ h0, Nat.le_trans ?_ h1, Nat.le_trans ?_ h2,
    Nat.le_trans ?_ h3, Nat.le_trans ?_ h4⟩
  all_goals
    simp only [Lane.mul, fill]
    repeat' first | exact Nat.le_refl _ | apply Nat.add_le_add | apply Nat.mul_le_mul | omega

private theorem mul_bounded {x y : Lane} (hx : x.bounded) (hy : y.tight) :
    ProductBound (x.mul y) ((B + 51) * (B - 1)) := by
  unfold Lane.bounded at hx
  exact mul_bound (by omega) hy

theorem fused_wide {x a m b n : Lane} (hx : x.bounded) (ha : a.tight)
    (hm : m.tight) (hb : b.tight) (hn : n.tight) :
    (((x.mul a).add (m.mul b)).add n).wide := by
  have := mul_bounded hx ha
  have := mul_bounded (tight_bounded hm) hb
  simp only [Lane.wide, Lane.add, ProductBound, Lane.tight] at *
  omega

theorem tail_wide {x b m : Lane} (hx : x.bounded) (hb : b.tight) (hm : m.tight) :
    ((x.mul b).add m).wide := by
  have := mul_bounded hx hb
  simp only [Lane.wide, Lane.add, ProductBound, Lane.tight] at *
  omega

/-- The two carry chains of `reduce_avx2` and `reduce_neon` in one lane. -/
def Lane.reduce (d : Lane) : Lane :=
  let d1 := d.x1 + d.x0 / B
  let d4 := d.x4 + d.x3 / B
  let d2 := d.x2 + d1 / B
  let h0 := d.x0 % B + 5 * (d4 / B)
  let h3 := d.x3 % B + d2 / B
  ⟨h0 % B, d1 % B + h0 / B, d2 % B, h3 % B, d4 % B + h3 / B⟩

theorem reduce_value (d : Lane) :
    d.value = d.reduce.value + (2 ^ 130 - 5) * ((d.x4 + d.x3 / B) / B) := by
  simp only [Lane.value, Lane.reduce, B]
  omega

theorem reduce_bounded (d : Lane) (hd : d.wide) : d.reduce.bounded := by
  simp only [Lane.bounded, Lane.reduce, Lane.wide, B] at *
  omega

/-- The additions before masking and the shift by two in the fold fit in
the SIMD instructions' 64-bit elements. -/
theorem reduce_fits (d : Lane) (hd : d.wide) :
    let d1 := d.x1 + d.x0 / B
    let d4 := d.x4 + d.x3 / B
    let d2 := d.x2 + d1 / B
    d.x0 < 2 ^ 64 ∧ d1 < 2 ^ 64 ∧ d2 < 2 ^ 64 ∧ d.x3 < 2 ^ 64 ∧ d4 < 2 ^ 64 ∧
      d.x0 % B + 5 * (d4 / B) < 2 ^ 64 ∧ d.x3 % B + d2 / B < 2 ^ 64 := by
  simp only [Lane.wide, B] at *
  omega

theorem fused_step {x a m b n : Lane} (hx : x.bounded) (ha : a.tight)
    (hm : m.tight) (hb : b.tight) (hn : n.tight) :
    let d := ((x.mul a).add (m.mul b)).add n
    d.reduce.bounded ∧ d.reduce.value % (2 ^ 130 - 5) =
      (x.value * a.value + m.value * b.value + n.value) % (2 ^ 130 - 5) := by
  intro d
  refine ⟨reduce_bounded _ (fused_wide hx ha hm hb hn), ?_⟩
  have h := reduce_value d
  unfold d at h ⊢
  rw [add_value, add_value] at h
  rw [mul_value, mul_value m b]
  omega

theorem tail_step {x b m : Lane} (hx : x.bounded) (hb : b.tight) (hm : m.tight) :
    let d := (x.mul b).add m
    d.reduce.bounded ∧ d.reduce.value % (2 ^ 130 - 5) =
      (x.value * b.value + m.value) % (2 ^ 130 - 5) := by
  intro d
  refine ⟨reduce_bounded _ (tail_wide hx hb hm), ?_⟩
  have h := reduce_value d
  unfold d at h ⊢
  rw [add_value] at h
  rw [mul_value]
  omega

/-- One carry sweep from limb zero to limb four, returning the multiple of
B⁵ that must be folded back at the bottom. -/
def Lane.sweep (d : Lane) : Lane × Nat :=
  let d1 := d.x1 + d.x0 / B
  let d2 := d.x2 + d1 / B
  let d3 := d.x3 + d2 / B
  let d4 := d.x4 + d3 / B
  (⟨d.x0 % B, d1 % B, d2 % B, d3 % B, d4 % B⟩, d4 / B)

def Lane.fold (x : Lane) (c : Nat) : Lane := { x with x0 := x.x0 + 5 * c }

/-- The two sweeps and last carry into limb one in `mul26`. -/
def Lane.normalize (d : Lane) : Lane :=
  let (x, c) := d.sweep
  let (y, e) := (x.fold c).sweep
  let z := y.fold e
  { z with x0 := z.x0 % B, x1 := z.x1 + z.x0 / B }

theorem normalize_value (d : Lane) :
    d.value = d.normalize.value + (2 ^ 130 - 5) *
      (d.sweep.2 + (d.sweep.1.fold d.sweep.2).sweep.2) := by
  simp only [Lane.value, Lane.normalize, Lane.fold, Lane.sweep, B]
  omega

/-- A carry past limb four on the second sweep implies that limb one
wrapped on that sweep, so it has room for the last carry. -/
theorem mul_tight {x y : Lane} (hx : x.tight) (hy : y.tight) :
    (x.mul y).normalize.tight := by
  have hd := mul_bound (x := x) (n := B - 1) (by unfold Lane.tight at hx; omega) hy
  generalize x.mul y = d at *
  simp only [ProductBound, Lane.tight, Lane.normalize, Lane.fold, Lane.sweep, B] at *
  omega

theorem mul_mod (x y : Lane) :
    (x.mul y).normalize.value % (2 ^ 130 - 5) = x.value * y.value % (2 ^ 130 - 5) := by
  rw [mul_value, normalize_value (x.mul y), Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left]

/-- Three successive squarings, as in `compute_powers`. -/
theorem powers {r : Lane} (hr : r.tight) :
    let r2 := (r.mul r).normalize
    let r4 := (r2.mul r2).normalize
    let r8 := (r4.mul r4).normalize
    r4.tight ∧ r8.tight ∧ r4.value % (2 ^ 130 - 5) = r.value ^ 4 % (2 ^ 130 - 5) ∧
      r8.value % (2 ^ 130 - 5) = r.value ^ 8 % (2 ^ 130 - 5) := by
  have h2 := mul_tight hr hr
  have h4 := mul_tight h2 h2
  have sq (x : Lane) (n : Nat) (hx : x.value % (2 ^ 130 - 5) = r.value^n % (2 ^ 130 - 5)) :
      (x.mul x).normalize.value % (2 ^ 130 - 5) = r.value^(n + n) % (2 ^ 130 - 5) := by
    rw [mul_mod, Nat.pow_add, Nat.mul_mod, hx, ← Nat.mul_mod]
  have e2 := sq r 1 (by rw [Nat.pow_one])
  have e4 := sq _ 2 e2
  exact ⟨h4, mul_tight h4 h4, e4, sq _ 4 e4⟩

/-- Only the low four limbs are masked. Lane zero may have bit 130 set
after folding the scalar accumulator into its first message block. -/
def unpack (n : Nat) : Lane :=
  ⟨n % B, n / B % B, n / B ^ 2 % B, n / B ^ 3 % B, n / B ^ 4⟩

theorem unpack_value (n : Nat) : (unpack n).value = n := by
  simp only [Lane.value, unpack, B]
  omega

theorem unpack_tight {n : Nat} (hn : n < 2 ^ 130) : (unpack n).tight := by
  simp only [Lane.tight, unpack, B]
  omega

/-- The single high bit appended to each complete 16-byte message block. -/
theorem message {m : Nat} (hm : m < 2 ^ 128) :
    (unpack (m + 2 ^ 128)).tight ∧ (unpack (m + 2 ^ 128)).value = m + 2 ^ 128 :=
  ⟨unpack_tight (by omega), unpack_value _⟩

/-- Fold the high bits of a sum as in lane initialization and the Horner
loop. The result may still be just above the prime. -/
def foldSum (n : Nat) : Nat := n % 2 ^ 130 + 5 * (n / 2 ^ 130)

theorem foldSum_mod (n : Nat) : foldSum n % (2 ^ 130 - 5) = n % (2 ^ 130 - 5) := by
  have h : n = foldSum n + (2 ^ 130 - 5) * (n / 2 ^ 130) := by
    unfold foldSum
    omega
  exact (Nat.add_mul_mod_self_left _ _ _).symm.trans (congrArg (· % (2 ^ 130 - 5)) h.symm)

theorem first_lane {h m : Nat} (hh : h < 5 * 2 ^ 128) (hm : m < 2 ^ 128) :
    let n := h + m + 2 ^ 128
    (unpack (foldSum n)).bounded ∧ (unpack (foldSum n)).value % (2 ^ 130 - 5) =
      n % (2 ^ 130 - 5) := by
  refine ⟨?_, by rw [unpack_value, foldSum_mod]⟩
  simp only [Lane.bounded, unpack, foldSum, B]
  omega

/-- Splitting the high limb at bit 24 and adding the carry from the low
128 bits, as in `lane_to_u128_hi`, recovers the full lane. -/
theorem join_lane {x : Lane} (hx : x.bounded) :
    let s := x.x0 + x.x1 * B + x.x2 * B ^ 2 + x.x3 * B ^ 3 + (x.x4 % 2 ^ 24) * B ^ 4
    let hi := x.x4 / 2 ^ 24 + s / 2 ^ 128
    s % 2 ^ 128 + hi * 2 ^ 128 = x.value ∧ hi ≤ 5 := by
  simp only [Lane.bounded, Lane.value, B] at *
  omega

theorem horner_input {h lo hi : Nat} (hh : h < 5 * 2 ^ 128) (hl : lo < 2 ^ 128) (hu : hi ≤ 5) :
    foldSum (h + lo + hi * 2 ^ 128) < 5 * 2 ^ 128 := by
  unfold foldSum
  omega

/-- Scalar Horner evaluation in message order, after undoing any physical
permutation of the four SIMD lanes. -/
def horner (r a b c d : Nat) : Nat := (((a * r + b) * r + c) * r + d) * r

/-- Starting the scalar loop at the previous Horner result gives the same
polynomial as updating all four lanes at once by r⁴. -/
theorem horner_four (r a b c d m0 m1 m2 m3 : Nat) :
    horner r (a * r ^ 4 + m0) (b * r ^ 4 + m1) (c * r ^ 4 + m2) (d * r ^ 4 + m3) =
      horner r (horner r a b c d + m0) m1 m2 m3 := by
  unfold horner
  grind only

/-- The fused update is two four-block updates with the intermediate
reduction deferred. -/
theorem fuse (r x m n : Nat) :
    x * r ^ 8 + m * r ^ 4 + n = (x * r ^ 4 + m) * r ^ 4 + n := by
  grind only

end rind.spec.poly1305.simd
