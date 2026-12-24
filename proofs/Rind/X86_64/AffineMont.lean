module
public import Rind.X86_64.AffineSub
@[expose] public section

/-! Single-word Montgomery cancellation in the mixed addition. With B = 2^64,
(p + 1) / B has only two terms, so one shift pair and one product suffice.
The squaring helpers reduce the low half first. The multipliers interleave
the same cancellation with adding each row of the product. -/

namespace rind.x86_64.affine
open rind.spec rind.x86_64.asm Words

/-- The accumulator after a cancellation, before the final subtraction. -/
structure Wide where
  low : Words
  high : W

def Wide.val (t : Wide) := t.low.val + 2^256 * t.high.toNat

def Wide.finish (t : Wide) := t.low.reduce t.high

/-- The six registers before a cancellation, least significant first. -/
structure Row where
  q : W
  rest : Words
  top : W

namespace Row

def val (x : Row) := x.q.toNat + 2^64 * (x.rest.val + 2^256 * x.top.toNat)

def correction (q : W) : Words :=
  ⟨q <<< 32, q >>> 32, mulLo q modulus.d, mulHi q modulus.d⟩

theorem correction_nat (q : W) : 2^64 * (correction q).val = q.toNat * (p256 + 1) := by
  have h := mul_toNat q modulus.d
  have hk : modulus.d.toNat = 0xffffffff00000001 := by decide
  rw [hk] at h
  have shift : (q <<< 32).toNat + 2^64 * (q >>> 32).toNat = q.toNat * 2^32 := by
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  simp only [correction, Words.val, p256]
  omega

def cancel (x : Row) : Wide :=
  let d := chain adc x.rest (correction x.q)
  ⟨d.1, (adc x.top 0 d.2).1⟩

theorem cancel_nat (x : Row) (h : x.top.toNat ≤ 1) :
    2^64 * x.cancel.val = x.val + x.q.toNat * p256 := by
  have hd := add_nat x.rest (correction x.q)
  have hc := correction_nat x.q
  have ht := adc_nat x.top 0 (chain adc x.rest (correction x.q)).2
  have hz : (0 : W).toNat = 0 := rfl
  rw [hz] at ht
  have hb := (chain adc x.rest (correction x.q)).2.toNat_le
  simp only [cancel, Wide.val, val, p256] at *
  omega

end Row

namespace Words

def lowRow (x : Words) : Row := ⟨x.a, ⟨x.b, x.c, x.d, 0⟩, 0⟩

def cancel (x : Words) := x.lowRow.cancel.low

theorem cancel_nat (x : Words) : 2^64 * x.cancel.val = x.val + x.a.toNat * p256 := by
  have h := Row.cancel_nat x.lowRow (by change (0 : W).toNat ≤ 1; decide)
  have hx : x.lowRow.val = x.val := by
    have hz : (0 : W).toNat = 0 := rfl
    simp only [lowRow, Row.val, val, hz]
    omega
  rw [hx, Wide.val, show x.lowRow.q = x.a from rfl] at h
  have hx' := x.lt
  have ha := x.a.isLt
  unfold cancel
  unfold p256 at *
  omega

def red4 (x : Words) := x.cancel.cancel.cancel.cancel

def quotient (x : Words) : Words :=
  ⟨x.a, x.cancel.a, x.cancel.cancel.a, x.cancel.cancel.cancel.a⟩

theorem mk_val (a b c d : W) : (Words.mk a b c d).val =
    a.toNat + 2^64 * b.toNat + 2^128 * c.toNat + 2^192 * d.toNat := rfl

theorem red4_nat (x : Words) : 2^256 * x.red4.val = x.val + x.quotient.val * p256 := by
  have h1 := x.cancel_nat
  have h2 := x.cancel.cancel_nat
  have h3 := x.cancel.cancel.cancel_nat
  have h4 := x.cancel.cancel.cancel.cancel_nat
  rw [quotient, mk_val x.a x.cancel.a x.cancel.cancel.a x.cancel.cancel.cancel.a, red4]
  unfold p256 at *
  omega

def sumWide (x y : Words) : Wide :=
  let d := chain adc x y
  ⟨d.1, (BitVec.ofBool d.2).setWidth 64⟩

theorem sumWide_nat (x y : Words) : (sumWide x y).val = x.val + y.val := by
  simp only [sumWide, Wide.val, ofBool_toNat, add_nat]

theorem square_val (x lo hi : Words) (hx : x.val < p256)
    (h : lo.val + 2^256 * hi.val = x.val * x.val) :
    (sumWide hi lo.red4).finish.val = p256RInv * x.val * x.val % p256 := by
  let t := sumWide hi lo.red4
  apply mont_val x x lo.quotient t.low t.high hx hx
  change 2^256 * (sumWide hi lo.red4).val = _
  rw [sumWide_nat, Nat.mul_add, red4_nat]
  omega

end Words
set_option maxHeartbeats 1500000

namespace Row

/-- First product row, with MUL and explicit propagation into RDX. -/
def firstQ (x : W) (y : Words) : Row :=
  let b := mac x y.b (mulHi x y.a)
  let c := mac x y.c b.2
  let d := mac x y.d c.2
  ⟨mulLo x y.a, ⟨b.1, c.1, d.1, d.2⟩, 0⟩

theorem firstQ_nat (x : W) (y : Words) : (firstQ x y).val = x.toNat * y.val := by
  have ha := mul_toNat x y.a
  have hb := mac_toNat x y.b (mulHi x y.a)
  have hc := mac_toNat x y.c (mac x y.b (mulHi x y.a)).2
  have hd := mac_toNat x y.d (mac x y.c (mac x y.b (mulHi x y.a)).2).2
  have hz : (0 : W).toNat = 0 := rfl
  simp only [firstQ, val, Words.val, hz]
  linarith

/-- First product row, with MULX and one carry chain. -/
def firstX (x : W) (y : Words) : Row :=
  let b := adc (mulHi x y.a) (mulLo x y.b) false
  let c := adc (mulHi x y.b) (mulLo x y.c) b.2
  let d := adc (mulHi x y.c) (mulLo x y.d) c.2
  let e := adc (mulHi x y.d) 0 d.2
  ⟨mulLo x y.a, ⟨b.1, c.1, d.1, e.1⟩, 0⟩

theorem firstX_nat (x : W) (y : Words) : (firstX x y).val = x.toNat * y.val := by
  let b := adc (mulHi x y.a) (mulLo x y.b) false
  let c := adc (mulHi x y.b) (mulLo x y.c) b.2
  let d := adc (mulHi x y.c) (mulLo x y.d) c.2
  have hb := adc_nat (mulHi x y.a) (mulLo x y.b) false
  have hc := adc_nat (mulHi x y.b) (mulLo x y.c) b.2
  have hd := adc_nat (mulHi x y.c) (mulLo x y.d) c.2
  have he := adc_nat (mulHi x y.d) 0 d.2
  have hz : (0 : W).toNat = 0 := rfl
  have hf : (adc (mulHi x y.d) 0 d.2).2 = false := by
    have hh := mulx4x.mulHi_le x y.d
    have ht := d.2.toNat_le
    simp only [adc, hz, decide_eq_false_iff_not]
    omega
  rw [hf, hz, Bool.toNat_false] at he
  rw [Bool.toNat_false] at hb
  simp only [firstX, val, Words.val, hz]
  linarith only [hb, hc, hd, he, mul_toNat x y.a, mul_toNat x y.b, mul_toNat x y.c, mul_toNat x y.d]

/-- The middle columns add the previous high word before the low product. -/
def column (x y t h : W) : W × W :=
  acc (acc (t, mulHi x y) h) (mulLo x y)

theorem column_nat (x y t h : W) :
    (column x y t h).1.toNat + 2^64 * (column x y t h).2.toNat =
      x.toNat * y.toNat + t.toNat + h.toNat := by
  have hm := mul_toNat x y
  have hu := mul_le x y
  have hb := acc_toNat (t, mulHi x y) h (by simp only; omega)
  simp only at hb
  have hc := acc_toNat (acc (t, mulHi x y) h) (mulLo x y) (by omega)
  unfold column
  omega

def nextQ (x : W) (y : Words) (t : Wide) : Row :=
  let a := mac x y.a t.low.a
  let b := column x y.b t.low.b a.2
  let c := column x y.c t.low.c b.2
  let d := acc (t.low.d, mulHi x y.d) c.2
  let z := adc d.1 (mulLo x y.d) false
  let u := adc t.high d.2 z.2
  ⟨a.1, ⟨b.1, c.1, z.1, u.1⟩, (BitVec.ofBool u.2).setWidth 64⟩

theorem nextQ_nat (x : W) (y : Words) (t : Wide) :
    (nextQ x y t).val = x.toNat * y.val + t.val := by
  let a := mac x y.a t.low.a
  let b := column x y.b t.low.b a.2
  let c := column x y.c t.low.c b.2
  let d := acc (t.low.d, mulHi x y.d) c.2
  let z := adc d.1 (mulLo x y.d) false
  have ha := mac_toNat x y.a t.low.a
  have hb := column_nat x y.b t.low.b a.2
  have hc := column_nat x y.c t.low.c b.2
  have hd := acc_toNat (t.low.d, mulHi x y.d) c.2 (by
    have := mulx4x.mulHi_le x y.d
    simp only
    omega)
  have hz := adc_nat d.1 (mulLo x y.d) false
  rw [Bool.toNat_false] at hz
  have hu := adc_nat t.high d.2 z.2
  simp only [nextQ, val, Words.val, Wide.val, ofBool_toNat]
  linarith only [ha, hb, hc, hd, hz, hu, mul_toNat x y.d]

/-- The two independent carry chains interleave the high and low halves.
After the last MULX, both carries flow into the sixth word. -/
def nextX (x : W) (y : Words) (t : Wide) : Row :=
  let a := adc t.low.a (mulLo x y.a) false
  let b := adc t.low.b (mulHi x y.a) false
  let c := adc b.1 (mulLo x y.b) a.2
  let d := adc t.low.c (mulHi x y.b) b.2
  let e := adc d.1 (mulLo x y.c) c.2
  let f := adc t.low.d (mulHi x y.c) d.2
  let g := adc f.1 (mulLo x y.d) e.2
  let h := adc t.high (mulHi x y.d) f.2
  let i := adc h.1 0 g.2
  let j := adc 0 0 h.2
  ⟨a.1, ⟨c.1, e.1, g.1, i.1⟩, (adc j.1 0 i.2).1⟩

private theorem two_carries (h i : Bool) :
    (adc (adc 0 0 h).1 0 i).1.toNat = h.toNat + i.toNat := by cases h <;> cases i <;> decide

theorem nextX_nat (x : W) (y : Words) (t : Wide) :
    (nextX x y t).val = x.toNat * y.val + t.val := by
  let a := adc t.low.a (mulLo x y.a) false
  let b := adc t.low.b (mulHi x y.a) false
  let c := adc b.1 (mulLo x y.b) a.2
  let d := adc t.low.c (mulHi x y.b) b.2
  let e := adc d.1 (mulLo x y.c) c.2
  let f := adc t.low.d (mulHi x y.c) d.2
  let g := adc f.1 (mulLo x y.d) e.2
  let h := adc t.high (mulHi x y.d) f.2
  have ha := adc_nat t.low.a (mulLo x y.a) false
  have hb := adc_nat t.low.b (mulHi x y.a) false
  have hc := adc_nat b.1 (mulLo x y.b) a.2
  have hd := adc_nat t.low.c (mulHi x y.b) b.2
  have he := adc_nat d.1 (mulLo x y.c) c.2
  have hf := adc_nat t.low.d (mulHi x y.c) d.2
  have hg := adc_nat f.1 (mulLo x y.d) e.2
  have hh := adc_nat t.high (mulHi x y.d) f.2
  have hi := adc_nat h.1 0 g.2
  simp only [Bool.toNat_false] at ha hb
  rw [show (0 : W).toNat = 0 from rfl] at hi
  simp only [nextX, val, Words.val, Wide.val, two_carries]
  linarith only [ha, hb, hc, hd, he, hf, hg, hh, hi,
    mul_toNat x y.a, mul_toNat x y.b, mul_toNat x y.c, mul_toNat x y.d]

def first (adx : Bool) (x : W) (y : Words) := if adx then firstX x y else firstQ x y
def nextRow (adx : Bool) (x : W) (y : Words) (t : Wide) :=
  if adx then nextX x y t else nextQ x y t

/-- Bounding the incoming accumulator by twice the radix ensures that the
sixth word is at most one and the next cancellation preserves that bound. -/
theorem pass (r : Row) (x : W) (y : Words) (t : Nat) (ht : t < 2 * 2^256)
    (he : r.val = x.toNat * y.val + t) :
    2^64 * r.cancel.val = x.toNat * y.val + t + r.q.toNat * p256 ∧ r.cancel.val < 2 * 2^256 := by
  have hxy := Nat.mul_le_mul (show x.toNat ≤ 2^64 - 1 by omega) (show y.val ≤ 2^256 - 1 by have := y.lt; omega)
  have htop : r.top.toNat ≤ 1 := by unfold val at he; omega
  have hc := r.cancel_nat htop
  rw [he] at hc
  refine ⟨hc, ?_⟩
  unfold p256 at hc
  omega

theorem first_pass (adx : Bool) (x : W) (y : Words) :
    let r := first adx x y
    2^64 * r.cancel.val = x.toNat * y.val + r.q.toNat * p256 ∧ r.cancel.val < 2 * 2^256 := by
  exact pass _ x y 0 (by decide) (by cases adx; exact firstQ_nat x y; exact firstX_nat x y)

theorem next_pass (adx : Bool) (x : W) (y : Words) (t : Wide) (ht : t.val < 2 * 2^256) :
    let r := nextRow adx x y t
    2^64 * r.cancel.val = x.toNat * y.val + t.val + r.q.toNat * p256 ∧ r.cancel.val < 2 * 2^256 := by
  exact pass _ x y t.val ht (by cases adx; exact nextQ_nat x y t; exact nextX_nat x y t)

def product (adx : Bool) (x y : Words) : Wide :=
  let a := first adx x.a y
  let b := nextRow adx x.b y a.cancel
  let c := nextRow adx x.c y b.cancel
  (nextRow adx x.d y c.cancel).cancel

private theorem combine (x y : Words) (a b c d : Row)
    (ha : 2^64 * a.cancel.val = x.a.toNat * y.val + a.q.toNat * p256)
    (hb : 2^64 * b.cancel.val = x.b.toNat * y.val + a.cancel.val + b.q.toNat * p256)
    (hc : 2^64 * c.cancel.val = x.c.toNat * y.val + b.cancel.val + c.q.toNat * p256)
    (hd : 2^64 * d.cancel.val = x.d.toNat * y.val + c.cancel.val + d.q.toNat * p256) :
    2^256 * d.cancel.val = x.val * y.val + (Words.mk a.q b.q c.q d.q).val * p256 := by
  rw [mk_val a.q b.q c.q d.q]
  conv => rhs; lhs; lhs; unfold Words.val
  linarith only [ha,hb,hc,hd]

theorem product_nat (adx : Bool) (x y : Words) :
    ∃ q : Words, 2^256 * (product adx x y).val = x.val * y.val + q.val * p256 := by
  let a := first adx x.a y
  let b := nextRow adx x.b y a.cancel
  let c := nextRow adx x.c y b.cancel
  let d := nextRow adx x.d y c.cancel
  have ha := first_pass adx x.a y
  have hb := next_pass adx x.b y a.cancel ha.2
  have hc := next_pass adx x.c y b.cancel hb.2
  have hd := next_pass adx x.d y c.cancel hc.2
  exact ⟨_, combine x y a b c d ha.1 hb.1 hc.1 hd.1⟩

theorem product_val (adx : Bool) (x y : Words) (hx : x.val < p256) (hy : y.val < p256) :
    (product adx x y).finish.val = p256RInv * x.val * y.val % p256 := by
  obtain ⟨q, h⟩ := product_nat adx x y
  exact mont_val x y q _ _ hx hy h

end Row

end rind.x86_64.affine
