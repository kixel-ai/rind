module
public import Rind.X86_64.AffineMont
@[expose] public section

/-! Before Montgomery cancellation the two squares compute the six
off-diagonal products, double their sum and add the four squares. -/

namespace rind.x86_64.affine
open rind.x86_64.asm Words rind.spec

set_option maxHeartbeats 1800000
set_option exponentiation.threshold 512

structure Cross where
  a : W
  b : W
  c : W
  d : W
  e : W
  f : W

namespace Cross

def val (z : Cross) : Nat :=
  z.a.toNat + 2^64 * z.b.toNat + 2^128 * z.c.toNat + 2^192 * z.d.toNat +
    2^256 * z.e.toNat + 2^320 * z.f.toNat

def terms (x : Words) : Nat :=
  x.a.toNat * x.b.toNat + 2^64 * (x.a.toNat * x.c.toNat) +
    2^128 * (x.a.toNat * x.d.toNat + x.b.toNat * x.c.toNat) +
    2^192 * (x.b.toNat * x.d.toNat) + 2^256 * (x.c.toNat * x.d.toNat)

def baseline (x : Words) : Cross :=
  let b := mac x.c x.a (mulHi x.a x.b)
  let c := mac x.d x.a b.2
  let d := mac x.c x.b c.1
  let e := acc (mac x.d x.b c.2) d.2
  let f := mac x.d x.c e.2
  ⟨mulLo x.a x.b, b.1, d.1, e.1, f.1, f.2⟩

theorem baseline_nat (x : Words) : (baseline x).val = terms x := by
  let b := mac x.c x.a (mulHi x.a x.b)
  let c := mac x.d x.a b.2
  let d := mac x.c x.b c.1
  let e := acc (mac x.d x.b c.2) d.2
  have hb := mac_toNat x.c x.a (mulHi x.a x.b)
  have hc := mac_toNat x.d x.a b.2
  have hd := mac_toNat x.c x.b c.1
  have h := mac_toNat x.d x.b c.2
  have he := acc_toNat (mac x.d x.b c.2) d.2 (by have := mul_le x.d x.b; omega)
  have hf := mac_toNat x.d x.c e.2
  simp only [baseline, val, terms]
  linarith only [mul_toNat x.a x.b, hb, hc, hd, h, he, hf]

/-- Adding a carry to the high half of a product cannot overflow. -/
theorem high (x y : W) (c : Bool) : (adc (mulHi x y) 0 c).2 = false := by
  have hh := mulx4x.mulHi_le x y
  have hc := c.toNat_le
  simp only [adc, show (0 : W).toNat = 0 from rfl, decide_eq_false_iff_not]
  omega

def accelerated (x : Words) : Cross :=
  let b := adc (mulHi x.a x.b) (mulLo x.a x.c) false
  let c := adc (mulHi x.a x.c) (mulLo x.a x.d) b.2
  let d := adc (mulHi x.a x.d) 0 c.2
  let e := adc c.1 (mulLo x.b x.c) false
  let f := adc d.1 (mulHi x.b x.c) false
  let g := adc f.1 (mulLo x.b x.d) e.2
  let h := adc 0 (mulHi x.b x.d) f.2
  let i := adc h.1 0 g.2
  let j := adc i.1 (mulLo x.c x.d) false
  let k := adc (mulHi x.c x.d) 0 j.2
  ⟨mulLo x.a x.b, b.1, e.1, g.1, j.1, k.1⟩

theorem accelerated_nat (x : Words) : (accelerated x).val = terms x := by
  let b := adc (mulHi x.a x.b) (mulLo x.a x.c) false
  let c := adc (mulHi x.a x.c) (mulLo x.a x.d) b.2
  let d := adc (mulHi x.a x.d) 0 c.2
  let e := adc c.1 (mulLo x.b x.c) false
  let f := adc d.1 (mulHi x.b x.c) false
  let g := adc f.1 (mulLo x.b x.d) e.2
  let h := adc 0 (mulHi x.b x.d) f.2
  let i := adc h.1 0 g.2
  let j := adc i.1 (mulLo x.c x.d) false
  have hb := adc_nat (mulHi x.a x.b) (mulLo x.a x.c) false
  have hc := adc_nat (mulHi x.a x.c) (mulLo x.a x.d) b.2
  have hd := adc_nat (mulHi x.a x.d) 0 c.2
  have he := adc_nat c.1 (mulLo x.b x.c) false
  have hf := adc_nat d.1 (mulHi x.b x.c) false
  have hg := adc_nat f.1 (mulLo x.b x.d) e.2
  have hh := adc_nat 0 (mulHi x.b x.d) f.2
  have hi := adc_nat h.1 0 g.2
  have hj := adc_nat i.1 (mulLo x.c x.d) false
  have hk := adc_nat (mulHi x.c x.d) 0 j.2
  have hh0 : h.2 = false := by
    have := mulx4x.mulHi_le x.b x.d
    have := f.2.toNat_le
    simp only [h, adc, show (0 : W).toNat = 0 from rfl, decide_eq_false_iff_not]
    omega
  rw [high] at hd hk
  rw [show (adc 0 (mulHi x.b x.d) f.2).2 = false from hh0] at hh
  simp only [Bool.toNat_false, show (0 : W).toNat = 0 from rfl] at hb hd he hf hh hi hj hk
  have hi0 : (adc h.1 0 g.2).2.toNat = 0 := by
    have := mul_le x.b x.d
    have := mul_toNat x.b x.d
    have := mulx4x.mulHi_le x.b x.c
    have := e.2.toNat_le
    change f.1.toNat + 2^64 * f.2.toNat = _ at hf
    change g.1.toNat + 2^64 * g.2.toNat = _ at hg
    change h.1.toNat + _ = _ at hh
    omega
  rw [hi0] at hi
  simp only [accelerated, val, terms]
  linarith only [hb,hc,hd,he,hf,hg,hh,hi,hj,hk,mul_toNat x.a x.b,mul_toNat x.a x.c,
    mul_toNat x.a x.d,mul_toNat x.b x.c,mul_toNat x.b x.d,mul_toNat x.c x.d]

/-- Seven words starting at weight B, after doubling the cross products. -/
structure Twice where
  lo : Cross
  hi : W

def Twice.val (t : Twice) := t.lo.val + 2^384 * t.hi.toNat

def twice (z : Cross) : Twice :=
  let a := adc z.a z.a false
  let b := adc z.b z.b a.2
  let c := adc z.c z.c b.2
  let d := adc z.d z.d c.2
  let e := adc z.e z.e d.2
  let f := adc z.f z.f e.2
  ⟨⟨a.1, b.1, c.1, d.1, e.1, f.1⟩, (BitVec.ofBool f.2).setWidth 64⟩

theorem twice_nat (z : Cross) : z.twice.val = 2 * z.val := by
  let a := adc z.a z.a false
  let b := adc z.b z.b a.2
  let c := adc z.c z.c b.2
  let d := adc z.d z.d c.2
  let e := adc z.e z.e d.2
  have ha := adc_nat z.a z.a false
  rw [Bool.toNat_false] at ha
  simp only [twice, Twice.val, val, ofBool_toNat]
  linarith only [ha, adc_nat z.b z.b a.2, adc_nat z.c z.c b.2, adc_nat z.d z.d c.2,
    adc_nat z.e z.e d.2, adc_nat z.f z.f e.2]

/-- The baseline pushes the carry into the high product word before
adding that word. ADOX adds all three operands directly. -/
def addHigh (adx : Bool) (t x : W) (c : Bool) :=
  if adx then adc t (mulHi x x) c else adc t (adc (mulHi x x) 0 c).1 false

theorem addHigh_nat (adx : Bool) (t x : W) (c : Bool) :
    (addHigh adx t x c).1.toNat + 2^64 * (addHigh adx t x c).2.toNat =
      t.toNat + (mulHi x x).toNat + c.toNat := by
  cases adx
  · have h := adc_nat (mulHi x x) 0 c
    rw [high, Bool.toNat_false, show (0 : W).toNat = 0 from rfl] at h
    simp only [addHigh, Bool.false_eq_true, ↓reduceIte, adc_nat, Bool.toNat_false]
    omega
  · exact adc_nat t (mulHi x x) c

structure Square where
  lo : Words
  hi : Words
  carry : Bool

def Square.val (z : Square) := z.lo.val + 2^256 * z.hi.val + 2^512 * z.carry.toNat

def diagonal (adx : Bool) (x : Words) (t : Twice) : Square :=
  let a := adc t.lo.a (mulHi x.a x.a) false
  let b := adc t.lo.b (mulLo x.b x.b) a.2
  let c := addHigh adx t.lo.c x.b b.2
  let d := adc t.lo.d (mulLo x.c x.c) c.2
  let e := addHigh adx t.lo.e x.c d.2
  let f := adc t.lo.f (mulLo x.d x.d) e.2
  let g := adc t.hi (mulHi x.d x.d) f.2
  ⟨⟨mulLo x.a x.a, a.1, b.1, c.1⟩, ⟨d.1, e.1, f.1, g.1⟩, g.2⟩

theorem diagonal_nat (adx : Bool) (x : Words) (t : Twice) :
    (diagonal adx x t).val = 2^64 * t.val + x.a.toNat * x.a.toNat +
      2^128 * (x.b.toNat * x.b.toNat) + 2^256 * (x.c.toNat * x.c.toNat) +
      2^384 * (x.d.toNat * x.d.toNat) := by
  let a := adc t.lo.a (mulHi x.a x.a) false
  let b := adc t.lo.b (mulLo x.b x.b) a.2
  let c := addHigh adx t.lo.c x.b b.2
  let d := adc t.lo.d (mulLo x.c x.c) c.2
  let e := addHigh adx t.lo.e x.c d.2
  let f := adc t.lo.f (mulLo x.d x.d) e.2
  have ha := adc_nat t.lo.a (mulHi x.a x.a) false
  rw [Bool.toNat_false] at ha
  simp only [diagonal, Square.val, Twice.val, val, Words.val]
  linarith only [ha, adc_nat t.lo.b (mulLo x.b x.b) a.2, addHigh_nat adx t.lo.c x.b b.2,
    adc_nat t.lo.d (mulLo x.c x.c) c.2, addHigh_nat adx t.lo.e x.c d.2,
    adc_nat t.lo.f (mulLo x.d x.d) e.2, adc_nat t.hi (mulHi x.d x.d) f.2,
    mul_toNat x.a x.a, mul_toNat x.b x.b, mul_toNat x.c x.c, mul_toNat x.d x.d]

def square (adx : Bool) (x : Words) :=
  diagonal adx x (if adx then accelerated x else baseline x).twice

theorem square_nat (adx : Bool) (x : Words) :
    (square adx x).lo.val + 2^256 * (square adx x).hi.val = x.val * x.val := by
  have h : (square adx x).val = x.val * x.val := by
    rw [square, diagonal_nat, twice_nat]
    have he : (if adx then accelerated x else baseline x).val = terms x := by
      split
      · exact accelerated_nat x
      · exact baseline_nat x
    rw [he]
    unfold terms Words.val
    ring
  have hx := Nat.mul_lt_mul'' x.lt x.lt
  unfold Square.val at h
  omega

def output (adx : Bool) (x : Words) : Words :=
  let t := square adx x
  (sumWide t.hi t.lo.red4).finish

theorem output_val (adx : Bool) (x : Words) (h : x.val < p256) :
    (output adx x).val = p256RInv * x.val * x.val % p256 :=
  square_val x _ _ h (square_nat adx x)

end Cross
end rind.x86_64.affine
