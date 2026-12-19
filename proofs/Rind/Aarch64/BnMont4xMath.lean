module
public import Rind.Aarch64.BnMontSub
@[expose] public section

/-! The four-limb path keeps four accumulator words in registers. A row
folds in one word of y and one quotient word at a time. `red_nat` covers
the limbs that fix the quotient and `tail_nat` the later ones. -/

open rind.aarch64.asm rind.mont
namespace rind.aarch64.bn

def quad (a b c d : W) : Nat := a.toNat + 2^64 * b.toNat + 2^128 * c.toNat + 2^192 * d.toNat

theorem quad_lt (a b c d : W) : quad a b c d < 2^256 := by
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
  unfold quad; omega

theorem quad_shift (a b c d e : W) :
    quad a b c d + 2^256 * e.toNat = a.toNat + 2^64 * quad b c d e := by unfold quad; omega

theorem bit_nat (c : Bool) : (bit c).toNat = c.toNat := by cases c <;> rfl

theorem add_bit (x : W) (c : Bool) (h : x.toNat ≤ 2) : (x + bit c).toNat = x.toNat + c.toNat := by
  have := Bool.toNat_le c
  rw [BitVec.toNat_add, bit_nat]; omega

/-- An ADCS chain over four words. -/
theorem quad_add (a0 a1 a2 a3 b0 b1 b2 b3 : W) (c : Bool) :
    let c1 := carry a0 b0 c
    let c2 := carry a1 b1 c1
    let c3 := carry a2 b2 c2
    quad (adcV a0 b0 c) (adcV a1 b1 c1) (adcV a2 b2 c2) (adcV a3 b3 c3) +
      2^256 * (carry a3 b3 c3).toNat = quad a0 a1 a2 a3 + quad b0 b1 b2 b3 + c.toNat := by
  intro c1 c2 c3
  have h0 : _ + 2^64 * c1.toNat = _ := adc_carry a0 b0 c
  have h1 : _ + 2^64 * c2.toNat = _ := adc_carry a1 b1 c1
  have h2 : _ + 2^64 * c3.toNat = _ := adc_carry a2 b2 c2
  have h3 := adc_carry a3 b3 c3
  clear_value c1 c2 c3
  unfold quad; omega

theorem quad_mul (a0 a1 a2 a3 b : W) :
    quad (a0*b) (a1*b) (a2*b) (a3*b) +
      2^64 * quad (mulHi a0 b) (mulHi a1 b) (mulHi a2 b) (mulHi a3 b) = quad a0 a1 a2 a3 * b.toNat := by
  have h0 := mul_toNat a0 b
  have h1 := mul_toNat a1 b
  have h2 := mul_toNat a2 b
  have h3 := mul_toNat a3 b
  unfold quad
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]
  omega

theorem quad_mul_le (a0 a1 a2 a3 b : W) : quad a0 a1 a2 a3 * b.toNat ≤ (2^256-1) * (2^64-1) :=
  Nat.mul_le_mul (Nat.le_pred_of_lt (quad_lt _ _ _ _)) (Nat.le_pred_of_lt b.isLt)

/-- Add a four-limb product by one word. The final ADC cannot carry. -/
theorem mul_acc (t0 t1 t2 t3 a0 a1 a2 a3 b : W) :
    let c1 := carry t0 (a0*b) false
    let c2 := carry t1 (a1*b) c1
    let c3 := carry t2 (a2*b) c2
    let c4 := carry t3 (a3*b) c3
    let s1 := adcV t1 (a1*b) c1
    let s2 := adcV t2 (a2*b) c2
    let s3 := adcV t3 (a3*b) c3
    let d1 := carry s1 (mulHi a0 b) false
    let d2 := carry s2 (mulHi a1 b) d1
    let d3 := carry s3 (mulHi a2 b) d2
    (adcV t0 (a0*b) false).toNat + 2^64 * quad (adcV s1 (mulHi a0 b) false) (adcV s2 (mulHi a1 b) d1)
      (adcV s3 (mulHi a2 b) d2) (adcV (bit c4) (mulHi a3 b) d3) =
      quad t0 t1 t2 t3 + quad a0 a1 a2 a3 * b.toNat := by
  intro c1 c2 c3 c4 s1 s2 s3 d1 d2 d3
  have h1 : quad (adcV t0 (a0*b) false) s1 s2 s3 + 2^256 * c4.toNat =
    quad t0 t1 t2 t3 + quad (a0*b) (a1*b) (a2*b) (a3*b) + false.toNat := quad_add ..
  have h2 : quad (adcV s1 (mulHi a0 b) false) (adcV s2 (mulHi a1 b) d1) (adcV s3 (mulHi a2 b) d2)
      (adcV (bit c4) (mulHi a3 b) d3) + 2^256 * (carry (bit c4) (mulHi a3 b) d3).toNat =
    quad s1 s2 s3 (bit c4) + quad (mulHi a0 b) (mulHi a1 b) (mulHi a2 b) (mulHi a3 b) + false.toNat := quad_add ..
  have h3 := quad_mul a0 a1 a2 a3 b
  have h4 := quad_mul_le a0 a1 a2 a3 b
  have h5 := quad_lt t0 t1 t2 t3
  have h6 := quad_shift (adcV t0 (a0*b) false) s1 s2 s3 (bit c4)
  rw [bit_nat] at h6
  rw [Bool.toNat_false] at h1 h2
  clear_value d1 d2 d3 s1 s2 s3 c1 c2 c3 c4
  generalize quad a0 a1 a2 a3 * b.toNat = P at *
  omega

/-- CMP low, #1 recovers the carry out of the cancelled low word. -/
theorem cancel_carry (m x : W) (h : m + x = 0) :
    m.toNat + x.toNat = 2^64 * (carry x (~~~1#64) true).toNat := by
  have hm := congrArg BitVec.toNat h
  rw [BitVec.toNat_add, show (0 : W).toNat = 0 from rfl] at hm
  have := m.isLt
  have := x.isLt
  unfold carry
  rw [show (~~~1#64).toNat = 2^64-2 from rfl, Bool.toNat_true]
  by_cases hx : x.toNat = 0
  · rw [decide_eq_false (by omega), Bool.toNat_false]; omega
  · rw [decide_eq_true (by omega), Bool.toNat_true]; omega

theorem cancel_low {n w : W} (x : W) (h : (n.toNat * w.toNat + 1) % 2^64 = 0) : n * (x*w) + x = 0 := by
  have := mac_q n w x h
  rw [mac_arm] at this
  rwa [BitVec.mul_comm x]

/-- One word of y over the low four limbs, with the quotient word. -/
theorem red_nat (t0 t1 t2 t3 a0 a1 a2 a3 n0 n1 n2 n3 b w e : W)
    (h : (n0.toNat * w.toNat + 1) % 2^64 = 0) :
    let s0 := adcV t0 (a0*b) false
    let c1 := carry t0 (a0*b) false
    let s1 := adcV t1 (a1*b) c1
    let c2 := carry t1 (a1*b) c1
    let s2 := adcV t2 (a2*b) c2
    let c3 := carry t2 (a2*b) c2
    let s3 := adcV t3 (a3*b) c3
    let c4 := carry t3 (a3*b) c3
    let r1 := adcV s1 (mulHi a0 b) false
    let d1 := carry s1 (mulHi a0 b) false
    let r2 := adcV s2 (mulHi a1 b) d1
    let d2 := carry s2 (mulHi a1 b) d1
    let r3 := adcV s3 (mulHi a2 b) d2
    let d3 := carry s3 (mulHi a2 b) d2
    let r4 := adcV (bit c4) (mulHi a3 b) d3
    let q := s0 * w
    let f0 := carry s0 (~~~1#64) true
    let v1 := adcV r1 (n1*q) f0
    let f1 := carry r1 (n1*q) f0
    let v2 := adcV r2 (n2*q) f1
    let f2 := carry r2 (n2*q) f1
    let v3 := adcV r3 (n3*q) f2
    let f3 := carry r3 (n3*q) f2
    let v4 := adcV r4 e f3
    let f4 := carry r4 e f3
    let g1 := carry v1 (mulHi n0 q) false
    let g2 := carry v2 (mulHi n1 q) g1
    let g3 := carry v3 (mulHi n2 q) g2
    2^64 * (quad (adcV v1 (mulHi n0 q) false) (adcV v2 (mulHi n1 q) g1) (adcV v3 (mulHi n2 q) g2)
      (adcV v4 (mulHi n3 q) g3) + 2^256 * ((bit f4).toNat + (carry v4 (mulHi n3 q) g3).toNat)) =
      quad t0 t1 t2 t3 + 2^256 * e.toNat + quad a0 a1 a2 a3 * b.toNat + quad n0 n1 n2 n3 * q.toNat := by
  intro s0 c1 s1 c2 s2 c3 s3 c4 r1 d1 r2 d2 r3 d3 r4 q f0 v1 f1 v2 f2 v3 f3 v4 f4 g1 g2 g3
  have h1 : s0.toNat + 2^64 * quad r1 r2 r3 r4 = quad t0 t1 t2 t3 + quad a0 a1 a2 a3 * b.toNat := mul_acc ..
  have h2 : quad v1 v2 v3 v4 + 2^256 * f4.toNat = quad r1 r2 r3 r4 + quad (n1*q) (n2*q) (n3*q) e + f0.toNat :=
    quad_add ..
  have h3 : quad (adcV v1 (mulHi n0 q) false) (adcV v2 (mulHi n1 q) g1) (adcV v3 (mulHi n2 q) g2)
      (adcV v4 (mulHi n3 q) g3) + 2^256 * (carry v4 (mulHi n3 q) g3).toNat =
      quad v1 v2 v3 v4 + quad (mulHi n0 q) (mulHi n1 q) (mulHi n2 q) (mulHi n3 q) + false.toNat := quad_add ..
  have h4 := quad_mul n0 n1 n2 n3 q
  have h5 : (n0*q).toNat + s0.toNat = 2^64 * f0.toNat := cancel_carry _ _ (cancel_low _ h)
  have h6 := quad_shift (n0*q) (n1*q) (n2*q) (n3*q) e
  rw [bit_nat]
  rw [Bool.toNat_false] at h3
  clear_value g3 g2 g1 f4 v4 f3 v3 f2 v2 f1 v1 f0 q r4 d3 r3 d2 r2 d1 r1 c4 s3 c3 s2 c2 s1 c1 s0
  generalize quad a0 a1 a2 a3 * b.toNat = P at *
  generalize quad n0 n1 n2 n3 * q.toNat = M at *
  omega

/-- The same word over four later limbs. The low word is stored. -/
theorem tail_nat (t0 t1 t2 t3 a0 a1 a2 a3 n0 n1 n2 n3 b q e : W) :
    let s0 := adcV t0 (a0*b) false
    let c1 := carry t0 (a0*b) false
    let s1 := adcV t1 (a1*b) c1
    let c2 := carry t1 (a1*b) c1
    let s2 := adcV t2 (a2*b) c2
    let c3 := carry t2 (a2*b) c2
    let s3 := adcV t3 (a3*b) c3
    let c4 := carry t3 (a3*b) c3
    let r1 := adcV s1 (mulHi a0 b) false
    let d1 := carry s1 (mulHi a0 b) false
    let r2 := adcV s2 (mulHi a1 b) d1
    let d2 := carry s2 (mulHi a1 b) d1
    let r3 := adcV s3 (mulHi a2 b) d2
    let d3 := carry s3 (mulHi a2 b) d2
    let r4 := adcV (bit c4) (mulHi a3 b) d3
    let v0 := adcV s0 (n0*q) false
    let f0 := carry s0 (n0*q) false
    let v1 := adcV r1 (n1*q) f0
    let f1 := carry r1 (n1*q) f0
    let v2 := adcV r2 (n2*q) f1
    let f2 := carry r2 (n2*q) f1
    let v3 := adcV r3 (n3*q) f2
    let f3 := carry r3 (n3*q) f2
    let v4 := adcV r4 e f3
    let f4 := carry r4 e f3
    let g1 := carry v1 (mulHi n0 q) false
    let g2 := carry v2 (mulHi n1 q) g1
    let g3 := carry v3 (mulHi n2 q) g2
    v0.toNat + 2^64 * (quad (adcV v1 (mulHi n0 q) false) (adcV v2 (mulHi n1 q) g1) (adcV v3 (mulHi n2 q) g2)
      (adcV v4 (mulHi n3 q) g3) + 2^256 * ((bit f4).toNat + (carry v4 (mulHi n3 q) g3).toNat)) =
      quad t0 t1 t2 t3 + 2^256 * e.toNat + quad a0 a1 a2 a3 * b.toNat + quad n0 n1 n2 n3 * q.toNat := by
  intro s0 c1 s1 c2 s2 c3 s3 c4 r1 d1 r2 d2 r3 d3 r4 v0 f0 v1 f1 v2 f2 v3 f3 v4 f4 g1 g2 g3
  have h1 : s0.toNat + 2^64 * quad r1 r2 r3 r4 = quad t0 t1 t2 t3 + quad a0 a1 a2 a3 * b.toNat := mul_acc ..
  have h0 : v0.toNat + 2^64 * f0.toNat = s0.toNat + (n0*q).toNat + false.toNat := adc_carry ..
  have h2 : quad v1 v2 v3 v4 + 2^256 * f4.toNat = quad r1 r2 r3 r4 + quad (n1*q) (n2*q) (n3*q) e + f0.toNat :=
    quad_add ..
  have h3 : quad (adcV v1 (mulHi n0 q) false) (adcV v2 (mulHi n1 q) g1) (adcV v3 (mulHi n2 q) g2)
      (adcV v4 (mulHi n3 q) g3) + 2^256 * (carry v4 (mulHi n3 q) g3).toNat =
      quad v1 v2 v3 v4 + quad (mulHi n0 q) (mulHi n1 q) (mulHi n2 q) (mulHi n3 q) + false.toNat := quad_add ..
  have h4 := quad_mul n0 n1 n2 n3 q
  have h6 := quad_shift (n0*q) (n1*q) (n2*q) (n3*q) e
  rw [bit_nat]
  rw [Bool.toNat_false] at h0 h3
  clear_value g3 g2 g1 f4 v4 f3 v3 f2 v2 f1 v1 f0 v0 r4 d3 r3 d2 r2 d1 r1 c4 s3 c3 s2 c2 s1 c1 s0
  generalize quad a0 a1 a2 a3 * b.toNat = P at *
  generalize quad n0 n1 n2 n3 * q.toNat = M at *
  omega

/-! ## Digit strings -/

/-- Digits from word i on. -/
def high (f : Digits) (i : Nat) : Digits := fun j => f (i+j)

def upd (f : Digits) (i : Nat) (v : W) : Digits := fun j => if j = i then v else f j

theorem upd_same (f : Digits) (i : Nat) (v : W) : upd f i v i = v := ite_eq_left rfl
theorem upd_ne {f : Digits} {i j : Nat} {v : W} (h : j ≠ i) : upd f i v j = f j := ite_eq_right h

theorem val_succ (f : Digits) (n : Nat) : val f (n+1) = val f n + 2^(64*n) * (f n).toNat := by
  rw [Nat.mul_comm (2^(64*n))]; rfl

theorem val_four (f : Digits) : val f 4 = quad (f 0) (f 1) (f 2) (f 3) := by
  rw [val_succ, val_succ, val_succ, val_succ, show val f 0 = 0 from rfl]
  simp [quad]

theorem val_add (f : Digits) (m n : Nat) : val f (m+n) = val f m + 2^(64*m) * val (high f m) n := by
  induction n with
  | zero => simp [val, gsum]
  | succ n ih =>
    rw [← Nat.add_assoc, val_succ, ih, val_succ, Nat.mul_add, Nat.mul_add, Nat.pow_add, high]
    ring

theorem val_congr {f g : Digits} {n : Nat} (h : ∀ i < n, f i = g i) : val f n = val g n :=
  gsum_congr fun i hi => congrArg BitVec.toNat (h i hi)

theorem val_upd {f : Digits} {i n : Nat} {v : W} (h : n ≤ i) : val (upd f i v) n = val f n :=
  val_congr fun _ hj => upd_ne (by omega)

theorem val_zero (n : Nat) : val (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [val_succ, ih]; simp

theorem pow_word (i j : Nat) : 2^(64*(i+j)) = 2^(64*i) * 2^(64*j) := by rw [Nat.mul_add, Nat.pow_add]

/-- The four limbs held in registers. -/
def Four (d : Digits) (a b c e : W) : Prop := a = d 0 ∧ b = d 1 ∧ c = d 2 ∧ e = d 3

theorem Four.quad {d : Digits} {a b c e : W} (h : Four d a b c e) : quad a b c e = val d 4 := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  exact (val_four d).symm

/-- The low limbs after i words of y, with quotient words T 0 to T (i-1). -/
def RedEq (a b n t T : Digits) (r i w : Nat) : Prop :=
  2^(64*i) * w = val t 4 + val a 4 * val (high b r) i + val n 4 * val T i

theorem RedEq.step {a b n t T : Digits} {r i w w' : Nat} {q : W} (h : RedEq a b n t T r i w)
    (e : 2^64 * w' = w + val a 4 * (b (r+i)).toNat + val n 4 * q.toNat) :
    RedEq a b n t (upd T i q) r (i+1) w' := by
  unfold RedEq at *
  rw [val_succ _ i, val_succ _ i, val_upd le_rfl, upd_same, pow_word i 1, Nat.mul_assoc,
    show 2^(64*1) * w' = 2^64 * w' from rfl, e, show high b r i = b (r+i) from rfl]
  linear_combination h

/-- Limbs 4c+4 to 4c+7 after i words of y. T holds the quotient words and
then the output from word 4 on. -/
def RowEq (a b n t T : Digits) (r c i w : Nat) : Prop :=
  2^256 * val (high T 4) (4*c+i) + 2^(64*(4*c+4+i)) * w =
    val t (4*c+8) + val a (4*c+4) * val (high b r) 4 + val n (4*c+4) * val T 4 +
      2^(64*(4*c+4)) * (val (high a (4*c+4)) 4 * val (high b r) i + val (high n (4*c+4)) 4 * val T i)

theorem RedEq.start {a b n t T : Digits} {r w w' : Nat} (h : RedEq a b n t T r 4 w)
    (e : w' = w + val (high t 4) 4) : RowEq a b n t T r 0 0 w' := by
  have h1 : val t (4*0+8) = val t 4 + 2^(64*4) * val (high t 4) 4 := val_add t 4 4
  have h2 : 2^(64*4) * w = _ := h
  have p : 2^(64*(4*0+4+0)) = 2^(64*4) := by rw [Nat.mul_zero, Nat.zero_add, Nat.add_zero]
  have e1 : val (high T 4) (4*0+0) = 0 := rfl
  unfold RowEq
  rw [e, h1, p, e1, show val (high b r) 0 = 0 from rfl, show val T 0 = 0 from rfl,
    show 4*0+4 = 4 from rfl]
  generalize 2^(64*4) = P at h2 ⊢
  linear_combination h2

theorem RowEq.step {a b n t T : Digits} {r c i w w' : Nat} {o : W} (h : RowEq a b n t T r c i w)
    (hi : i < 4) (e : o.toNat + 2^64 * w' =
      w + val (high a (4*c+4)) 4 * (b (r+i)).toNat + val (high n (4*c+4)) 4 * (T i).toNat) :
    RowEq a b n t (upd T (4*c+4+i) o) r c (i+1) w' := by
  unfold RowEq at *
  have h1 : val (high (upd T (4*c+4+i) o) 4) (4*c+i) = val (high T 4) (4*c+i) :=
    val_congr fun j hj => upd_ne (by omega)
  have h2 : high (upd T (4*c+4+i) o) 4 (4*c+i) = o := by
    rw [high, show 4+(4*c+i) = 4*c+4+i by omega, upd_same]
  have p1 : 2^(64*(4*c+4+i)) = 2^256 * 2^(64*(4*c+i)) := by
    rw [show 4*c+4+i = 4+(4*c+i) by omega, pow_word]
  have p2 : 2^(64*(4*c+4)) * 2^(64*i) = 2^256 * 2^(64*(4*c+i)) := by rw [← p1, ← pow_word]
  rw [← Nat.add_assoc, ← Nat.add_assoc, val_succ _ (4*c+i), h1, h2, val_succ _ i, val_succ _ i,
    val_upd (by omega), val_upd (by omega), upd_ne (by omega), pow_word (4*c+4+i) 1, p1,
    show high b r i = b (r+i) from rfl, show 2^(64*1) = 2^64 from rfl]
  rw [p1] at h
  linear_combination h + 2^256 * 2^(64*(4*c+i)) * e +
    (val (high a (4*c+4)) 4 * (b (r+i)).toNat + val (high n (4*c+4)) 4 * (T i).toNat) * p2.symm

theorem RowEq.sum {a b n t T : Digits} {r c w : Nat} (h : RowEq a b n t T r c 4 w) :
    2^256 * val (high T 4) (4*c+4) + 2^(64*(4*c+8)) * w =
      val t (4*c+8) + val a (4*c+8) * val (high b r) 4 + val n (4*c+8) * val T 4 := by
  unfold RowEq at h
  rw [show 4*c+4+4 = 4*c+8 from rfl] at h
  rw [h, show val a (4*c+8) = _ from val_add a (4*c+4) 4, show val n (4*c+8) = _ from val_add n (4*c+4) 4]
  ring

set_option exponentiation.threshold 512 in
theorem RowEq.next {a b n t T : Digits} {r c w w' : Nat} (h : RowEq a b n t T r c 4 w)
    (e : w' = w + val (high t (4*c+8)) 4) : RowEq a b n t T r (c+1) 0 w' := by
  have hs := h.sum
  unfold RowEq
  rw [e, show 4*(c+1)+8 = 4*c+8+4 by omega, val_add t (4*c+8) 4, show 4*(c+1)+0 = 4*c+4 by omega,
    show 4*(c+1)+4+0 = 4*c+8 by omega,
    show val (high b r) 0 = 0 from rfl, show val T 0 = 0 from rfl]
  linear_combination hs

/-- The last four words and the carry complete a row. -/
theorem RowEq.finish {a b n t T T' : Digits} {r c w : Nat} {top : W} (h : RowEq a b n t T r c 4 w)
    (low : ∀ j, j < 4*c+8 → T' j = T j)
    (e : val (high T' (4*c+8)) 4 + 2^256 * top.toNat = w + (t (4*c+8)).toNat) :
    2^256 * val (upd (high T' 4) (4*c+8) top) (4*c+8+1) =
      val t (4*c+8+1) + val a (4*c+8) * val (high b r) 4 + val n (4*c+8) * val T 4 := by
  have hs := h.sum
  have h1 : val (high T' 4) (4*c+4) = val (high T 4) (4*c+4) := val_congr fun j hj => low _ (by omega)
  have h2 : val (high (high T' 4) (4*c+4)) 4 = val (high T' (4*c+8)) 4 :=
    val_congr fun j _ => congrArg T' (by omega)
  have p : 2^(64*(4*c+8)) = 2^(64*(4*c+4)) * 2^256 := pow_word (4*c+4) 4
  rw [val_succ _ (4*c+8), val_succ _ (4*c+8), upd_same, val_upd le_rfl, show val (high T' 4) (4*c+8) = _ from val_add _ (4*c+4) 4,
    h1, h2, p]
  rw [p] at hs
  linear_combination hs + 2^(64*(4*c+4)) * 2^256 * e

/-- A row of four words of y. -/
theorem Result.next4 {a b n t t' : Digits} {k i Q : Nat} (h : Result a b n t k i) (hQ : Q < 2^256)
    (e : 2^256 * val t' (k+1) = val t (k+1) + val a k * val (high b i) 4 + val n k * Q) :
    Result a b n t' k (i+4) := by
  obtain ⟨q, hq, he⟩ := h
  have hp : 2^(64*(i+4)) = 2^(64*i) * 2^256 := by rw [Nat.mul_add, Nat.pow_add]
  refine ⟨q + 2^(64*i) * Q, ?_, ?_⟩
  · rw [hp]
    have := Nat.mul_le_mul_left (2^(64*i)) (Nat.succ_le_of_lt hQ)
    rw [Nat.mul_succ] at this
    omega
  · rw [hp, Nat.mul_assoc, e, val_add b i 4]
    linear_combination he

end rind.aarch64.bn
