module
public import Rind.Aarch64.BnSqr8xAccum
@[expose] public section

/-! The shift pipeline adds the first square before entering each iteration.
EXTR propagates the shift bit independently of the carry flag. -/

open VG VG.AArch64 Rind.AArch64.BnMulMont rind.aarch64.asm rind.mont
namespace rind.aarch64.bn.sqr
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192

variable {p : Args} {u w : S} {i j r : Nat}

def top (x : W) := (x >>> 63).toNat

def twice (x y : W) := (x ++ y).extractLsb' 63 64

private theorem twice_eq (x y : W) :
    (twice x y).toNat + 2^64 * top x = 2*x.toNat + top y := by
  rw [twice, BitVec.extractLsb'_toNat, BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  simp only [top,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  have := x.isLt
  have := y.isLt
  omega

theorem twice_zero (x : W) : twice 0 x = x >>> 63 := by
  apply BitVec.eq_of_toNat_eq
  have h := twice_eq 0 x
  simpa [top] using h

def PairSum (a t0 t1 : W) (cin : Nat) (x y : W) (c : Bool) :=
  x.toNat + 2^64*y.toNat + 2^128*(c.toNat + top t1) =
    cin + 2*(t0.toNat + 2^64*t1.toNat) + a.toNat^2

theorem pair_start (a t : W) :
    PairSum a 0 t 0 (a*a) (adcV (mulHi a a) (t <<< 1) false) (carry (mulHi a a) (t <<< 1) false) := by
  have h : (t <<< 1).toNat + 2^64*top t = 2*t.toNat := by
    rw [BitVec.toNat_shiftLeft,top,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    have := t.isLt
    omega
  have prod := mul_toNat a a
  have eq := adc_carry (mulHi a a) (t <<< 1) false
  simp only [PairSum, sq, Bool.toNat_false, show (0 : W).toNat = 0 from rfl] at *
  omega

theorem pair_next (a t s z : W) (c : Bool) :
    let b := carry (a*a) (twice t z) c
    PairSum a t s (c.toNat + top z) (adcV (a*a) (twice t z) c)
      (adcV (mulHi a a) (twice s t) b) (carry (mulHi a a) (twice s t) b) := by
  intro b
  have eq : _ + 2^64 * b.toNat = _ := adc_carry (a*a) (twice t z) c
  have eq' := adc_carry (mulHi a a) (twice s t) b
  have prod := mul_toNat a a
  have := twice_eq t z
  have := twice_eq s t
  clear_value b
  rw [PairSum,sq]
  omega

def fourSquares (a b c d : W) :=
  a.toNat^2 + 2^128*b.toNat^2 + 2^256*c.toNat^2 + 2^384*d.toNat^2

/-- The last six words of the current block, and the flag passed to the next pair. -/
def finishSix (b c d t1 t2 t3 t4 t5 t6 t7 x y : W) (f : Bool) : Nat × Bool :=
  let f3 := carry (b*b) (twice t2 t1) f
  let f4 := carry (mulHi b b) (twice t3 t2) f3
  let f5 := carry (c*c) (twice t4 t3) f4
  let f6 := carry (mulHi c c) (twice t5 t4) f5
  let f7 := carry (d*d) (twice t6 t5) f6
  (oct x y (adcV (b*b) (twice t2 t1) f) (adcV (mulHi b b) (twice t3 t2) f3)
    (adcV (c*c) (twice t4 t3) f4) (adcV (mulHi c c) (twice t5 t4) f5)
    (adcV (d*d) (twice t6 t5) f6) (adcV (mulHi d d) (twice t7 t6) f7),
    carry (mulHi d d) (twice t7 t6) f7)

theorem finishSix_eq (a b c d t0 t1 t2 t3 t4 t5 t6 t7 x y : W) (f : Bool) (cin : Nat)
    (pair : PairSum a t0 t1 cin x y f) :
    let r := finishSix b c d t1 t2 t3 t4 t5 t6 t7 x y f
    r.1 + 2^512*(r.2.toNat + top t7) =
      cin + 2*oct t0 t1 t2 t3 t4 t5 t6 t7 + fourSquares a b c d := by
  let f3 := carry (b*b) (twice t2 t1) f
  let f4 := carry (mulHi b b) (twice t3 t2) f3
  let f5 := carry (c*c) (twice t4 t3) f4
  let f6 := carry (mulHi c c) (twice t5 t4) f5
  let f7 := carry (d*d) (twice t6 t5) f6
  have e3 : _ + 2^64 * f3.toNat = _ := adc_carry (b*b) (twice t2 t1) f
  have e4 : _ + 2^64 * f4.toNat = _ := adc_carry (mulHi b b) (twice t3 t2) f3
  have e5 : _ + 2^64 * f5.toNat = _ := adc_carry (c*c) (twice t4 t3) f4
  have e6 : _ + 2^64 * f6.toNat = _ := adc_carry (mulHi c c) (twice t5 t4) f5
  have e7 : _ + 2^64 * f7.toNat = _ := adc_carry (d*d) (twice t6 t5) f6
  have e8 := adc_carry (mulHi d d) (twice t7 t6) f7
  have := twice_eq t2 t1
  have := twice_eq t3 t2
  have := twice_eq t4 t3
  have := twice_eq t5 t4
  have := twice_eq t6 t5
  have := twice_eq t7 t6
  have := mul_toNat b b
  have := mul_toNat c c
  have := mul_toNat d d
  simp only [finishSix,oct,quad,fourSquares,PairSum,sq] at pair ⊢
  dsimp only [f7,f6,f5,f4,f3] at *
  omega

end rind.aarch64.bn.sqr
