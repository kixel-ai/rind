module
public import Rind.Aarch64.BnMont4xMath
@[expose] public section

/-! Eight-word multiply-accumulate. The off-diagonal product and the high
modulus chunks share one instruction sequence, including the incoming bit
above the accumulator. The low modulus chunk cancels the emitted word. -/

open rind.aarch64.asm rind.mont
namespace rind.aarch64.bn.sqr

def oct (a b c d e f g h : W) := quad a b c d + 2^256 * quad e f g h

theorem oct_lt (a b c d e f g h : W) : oct a b c d e f g h < 2^512 := by
  have := quad_lt a b c d
  have := quad_lt e f g h
  unfold oct; omega

theorem oct_mul (a b c d e f g h x : W) :
    oct (a*x) (b*x) (c*x) (d*x) (e*x) (f*x) (g*x) (h*x) +
      2^64 * oct (mulHi a x) (mulHi b x) (mulHi c x) (mulHi d x)
        (mulHi e x) (mulHi f x) (mulHi g x) (mulHi h x) =
    oct a b c d e f g h * x.toNat := by
  have := quad_mul a b c d x
  have := quad_mul e f g h x
  unfold oct
  rw [Nat.add_mul, Nat.mul_assoc]
  omega

theorem oct_add (a b c d e f g h i j k l m n o p : W) (z : Bool) :
    let c1 := carry a i z
    let c2 := carry b j c1
    let c3 := carry c k c2
    let c4 := carry d l c3
    let c5 := carry e m c4
    let c6 := carry f n c5
    let c7 := carry g o c6
    oct (adcV a i z) (adcV b j c1) (adcV c k c2) (adcV d l c3)
        (adcV e m c4) (adcV f n c5) (adcV g o c6) (adcV h p c7) +
        2^512 * (carry h p c7).toNat = oct a b c d e f g h + oct i j k l m n o p + z.toNat := by
  intro c1 c2 c3 c4 c5 c6 c7
  have h₁ : quad (adcV a i z) (adcV b j c1) (adcV c k c2) (adcV d l c3) + 2^256 * c4.toNat =
      quad a b c d + quad i j k l + z.toNat := quad_add ..
  have h₂ : quad (adcV e m c4) (adcV f n c5) (adcV g o c6) (adcV h p c7) + 2^256 * (carry h p c7).toNat =
      quad e f g h + quad m n o p + c4.toNat := quad_add ..
  clear_value c7 c6 c5 c4 c3 c2 c1
  unfold oct; omega

/-- Adding an eight-word value to itself, including its carry word. -/
theorem oct_double (a b c d e f g h : W) :
    let c1 := carry a a false
    let c2 := carry b b c1
    let c3 := carry c c c2
    let c4 := carry d d c3
    let c5 := carry e e c4
    let c6 := carry f f c5
    let c7 := carry g g c6
    oct (adcV a a false) (adcV b b c1) (adcV c c c2) (adcV d d c3)
        (adcV e e c4) (adcV f f c5) (adcV g g c6) (adcV h h c7) +
        2^512 * (carry h h c7).toNat = 2 * oct a b c d e f g h := by
  simpa only [two_mul, Bool.toNat_false, Nat.add_zero] using oct_add a b c d e f g h a b c d e f g h false

theorem mac8 (t0 t1 t2 t3 t4 t5 t6 t7 a0 a1 a2 a3 a4 a5 a6 a7 x : W) (cin : Bool) :
    let s0 := adcV t0 (a0*x) false
    let c1 := carry t0 (a0*x) false
    let s1 := adcV t1 (a1*x) c1
    let c2 := carry t1 (a1*x) c1
    let s2 := adcV t2 (a2*x) c2
    let c3 := carry t2 (a2*x) c2
    let s3 := adcV t3 (a3*x) c3
    let c4 := carry t3 (a3*x) c3
    let s4 := adcV t4 (a4*x) c4
    let c5 := carry t4 (a4*x) c4
    let s5 := adcV t5 (a5*x) c5
    let c6 := carry t5 (a5*x) c5
    let s6 := adcV t6 (a6*x) c6
    let c7 := carry t6 (a6*x) c6
    let s7 := adcV t7 (a7*x) c7
    let c8 := carry t7 (a7*x) c7
    let s8 := bit cin + bit c8
    let u0 := adcV s1 (mulHi a0 x) false
    let d1 := carry s1 (mulHi a0 x) false
    let u1 := adcV s2 (mulHi a1 x) d1
    let d2 := carry s2 (mulHi a1 x) d1
    let u2 := adcV s3 (mulHi a2 x) d2
    let d3 := carry s3 (mulHi a2 x) d2
    let u3 := adcV s4 (mulHi a3 x) d3
    let d4 := carry s4 (mulHi a3 x) d3
    let u4 := adcV s5 (mulHi a4 x) d4
    let d5 := carry s5 (mulHi a4 x) d4
    let u5 := adcV s6 (mulHi a5 x) d5
    let d6 := carry s6 (mulHi a5 x) d5
    let u6 := adcV s7 (mulHi a6 x) d6
    let d7 := carry s7 (mulHi a6 x) d6
    let u7 := adcV s8 (mulHi a7 x) d7
    let d8 := carry s8 (mulHi a7 x) d7
    s0.toNat + 2^64 * (oct u0 u1 u2 u3 u4 u5 u6 u7 + 2^512 * d8.toNat) =
      oct t0 t1 t2 t3 t4 t5 t6 t7 + 2^512 * cin.toNat + oct a0 a1 a2 a3 a4 a5 a6 a7 * x.toNat := by
  intro s0 c1 s1 c2 s2 c3 s3 c4 s4 c5 s5 c6 s6 c7 s7 c8 s8 u0 d1 u1 d2 u2 d3 u3 d4 u4 d5 u5 d6 u6 d7 u7 d8
  have lo : oct s0 s1 s2 s3 s4 s5 s6 s7 + 2^512 * c8.toNat =
      oct t0 t1 t2 t3 t4 t5 t6 t7 + oct (a0*x) (a1*x) (a2*x) (a3*x) (a4*x) (a5*x) (a6*x) (a7*x) +
        false.toNat := oct_add ..
  have hi : oct u0 u1 u2 u3 u4 u5 u6 u7 + 2^512 * d8.toNat = oct s1 s2 s3 s4 s5 s6 s7 s8 +
      oct (mulHi a0 x) (mulHi a1 x) (mulHi a2 x) (mulHi a3 x)
        (mulHi a4 x) (mulHi a5 x) (mulHi a6 x) (mulHi a7 x) + false.toNat := oct_add ..
  have top : s8.toNat = cin.toNat + c8.toNat := by
    rw [show s8 = bit cin + bit c8 from rfl, add_bit _ _ (by rw [bit_nat]; have := Bool.toNat_le cin; omega), bit_nat]
  have shift : s0.toNat + 2^64 * oct s1 s2 s3 s4 s5 s6 s7 s8 =
      oct s0 s1 s2 s3 s4 s5 s6 s7 + 2^512 * s8.toNat := by unfold oct quad; omega
  have := oct_mul a0 a1 a2 a3 a4 a5 a6 a7 x
  rw [Bool.toNat_false] at lo hi
  clear_value d8 u7 d7 u6 d6 u5 d5 u4 d4 u3 d3 u2 d2 u1 d1 u0 s8 c8 s7 c7 s6 c6 s5 c5 s4 c4 s3 c3 s2 c2 s1 c1 s0
  omega

end rind.aarch64.bn.sqr
