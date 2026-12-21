module
public import Rind.X86_64.RsazProd
@[expose] public section

/-!
# Column 31 of the square's reduction stays below `2^64`

Column 31 is the widest the reduction loop accumulates: 32 square products,
32 reduction products and a carry. With input limbs up to `2^29 + 63`, as
the normalization leaves them, the interval bound exceeds `2^64` by about
`2^41`, yet the column cannot wrap. Wrapping needs every one of those
products near its maximum, so `a₀`, the first digit `q₀` and the
modulus's lowest limb `n₀` sit within a few thousand of `2^29`; then
`a₀² + q₀·n₀`, which the first digit makes a multiple of `2^29`, has a
small nonzero residue instead.
-/

namespace rind.x86_64.rsaz_sqr

/-- The column's sum, split into the three products that involve `a₀`,
`q₀` and `n₀`, and the 60 others with the incoming carry. -/
theorem column31_lt (a0 a31 q0 q31 n0 n31 rest carry : Nat)
    (ha0 : a0 ≤ 536870975) (ha31 : a31 ≤ 536870975) (hq0 : q0 ≤ 536870911) (hq31 : q31 ≤ 536870911)
    (hn0 : n0 ≤ 536870911) (hn31 : n31 ≤ 536870911)
    (hrest : rest ≤ 30 * (536870975 * 536870975) + 30 * (536870911 * 536870911))
    (hc : carry < 2 ^ 35) (hmod : (a0 * a0 + q0 * n0) % 2 ^ 29 = 0) :
    2 * (a0 * a31) + q0 * n31 + q31 * n0 + rest + carry < 2 ^ 64 := by
  by_contra hge
  have p1 : a0 * a31 ≤ a0 * 536870975 := Nat.mul_le_mul_left a0 ha31
  have p2 : q0 * n31 ≤ q0 * 536870911 := Nat.mul_le_mul_left q0 hn31
  have p3 : q31 * n0 ≤ 536870911 * n0 := Nat.mul_le_mul_right n0 hq31
  have m1 : a0 * a31 ≤ 536870975 * 536870975 := Nat.mul_le_mul ha0 ha31
  have m2 : q0 * n31 ≤ 536870911 * 536870911 := Nat.mul_le_mul hq0 hn31
  have m3 : q31 * n0 ≤ 536870911 * 536870911 := Nat.mul_le_mul hq31 hn0
  have la : 2 ^ 29 - 4096 ≤ a0 := by omega
  have lq : 2 ^ 29 - 8192 ≤ q0 := by omega
  have ln : 2 ^ 29 - 8192 ≤ n0 := by omega
  obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hmod
  have hz : ((a0 : ℤ) - 2 ^ 29) * ((a0 : ℤ) - 2 ^ 29) + ((q0 : ℤ) - 2 ^ 29) * ((n0 : ℤ) - 2 ^ 29) =
      2 ^ 29 * ((t : ℤ) - 2 ^ 30 - 2 * ((a0 : ℤ) - 2 ^ 29) - ((q0 : ℤ) - 2 ^ 29) - ((n0 : ℤ) - 2 ^ 29)) := by
    have := congrArg (fun x : ℕ => (x : ℤ)) ht
    push_cast at this
    linear_combination this
  generalize hd : (a0 : ℤ) - 2 ^ 29 = d at hz
  generalize he : (q0 : ℤ) - 2 ^ 29 = e at hz
  generalize hf : (n0 : ℤ) - 2 ^ 29 = f at hz
  have d1 : -4096 ≤ d := by omega
  have d2 : d ≤ 63 := by omega
  have e1 : -8192 ≤ e := by omega
  have e2 : e ≤ -1 := by omega
  have f1 : -8192 ≤ f := by omega
  have f2 : f ≤ -1 := by omega
  have ad : |d| ≤ 4096 := abs_le.mpr ⟨d1, by omega⟩
  have dd : d * d ≤ 4096 * 4096 := by
    rw [← abs_mul_abs_self d]; exact mul_le_mul ad ad (abs_nonneg d) (by norm_num)
  have nef : e * f = -e * -f := (neg_mul_neg e f).symm
  have ef1 : 1 * 1 ≤ -e * -f := mul_le_mul (by omega) (by omega) (by norm_num) (by omega)
  have ef2 : -e * -f ≤ 8192 * 8192 := mul_le_mul (by omega) (by omega) (by omega) (by norm_num)
  have d0 : 0 ≤ d * d := mul_self_nonneg d
  omega

end rind.x86_64.rsaz_sqr

/-- info: 'rind.x86_64.rsaz_sqr.column31_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.rsaz_sqr.column31_lt
