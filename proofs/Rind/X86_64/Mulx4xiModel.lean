module
public import Rind.X86_64.Mulx4xModel
@[expose] public section

/-! # bn_mulx4x_internal's passes' first blocks, as words

`body0` is `bn_mulx4x_mont`'s, but for one addition's operands' order (`body0Fi_eq`). `outerHead` adds `t` into
`a·b`'s chain as it goes, rather than after its first three words (`outerHeadFi`), with the same identity
(`outerHeadi_nat`). -/

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.mul4x rind.x86_64.mulx4x

set_option linter.unusedSimpArgs false
set_option exponentiation.threshold 512

namespace rind.x86_64.mulx4xi

theorem adc_comm (x y : BitVec 64) (c : Bool) : adc x y c = adc y x c := by
  simp only [adc, BitVec.add_comm x y, Nat.add_comm x.toNat y.toNat]

/-- `body0`'s words, in the order the routine adds them. -/
def body0Fi (a0 a1 a2 a3 n0 n1 n2 n3 b q : BitVec 64) : Blk :=
  let s1 := (mulLo b a1 + mulHi b a0, decide (2 ^ 64 ≤ (mulLo b a1).toNat + (mulHi b a0).toNat))
  let s2 := adc (mulHi b a1) (mulLo b a2) s1.2
  let s3 := adc0 (mulHi b a2) s2.2
  let s4 := adc s3.1 (mulLo b a3) false
  let s5 := adc0 (mulHi b a3) s4.2
  nhead (mulLo b a0) s1.1 s2.1 s4.1 n0 n1 n2 n3 q false s5.2 s5.1

theorem body0Fi_eq (a0 a1 a2 a3 n0 n1 n2 n3 b q : BitVec 64) :
    body0Fi a0 a1 a2 a3 n0 n1 n2 n3 b q = body0F a0 a1 a2 a3 n0 n1 n2 n3 b q := by
  simp only [body0Fi, body0F, adc_comm (mulHi b a1)]

/-- An outer pass's first four words, for `b = b[i]`: `a·b + q·n + t`, `t` added word by word. -/
def outerHeadFi (a0 a1 a2 a3 n0 n1 n2 n3 t0 t1 t2 t3 b q : BitVec 64) : Blk :=
  let p0 := adc (mulLo b a0) t0 false
  let c1 := adc (mulHi b a0) (mulLo b a1) false
  let p1 := adc c1.1 t1 p0.2
  let c2 := adc (mulHi b a1) (mulLo b a2) c1.2
  let p2 := adc c2.1 t2 p1.2
  let c3 := adc (mulHi b a2) (mulLo b a3) c2.2
  let p3 := adc c3.1 t3 p2.2
  let c4 := adc0 (mulHi b a3) c3.2
  let p4 := adc0 c4.1 p3.2
  nhead p0.1 p1.1 p2.1 p3.1 n0 n1 n2 n3 q false false p4.1

theorem outerHeadFi_of (a0 a1 a2 a3 n0 n1 n2 n3 t0 t1 t2 t3 b q : BitVec 64) :
    (outerHeadFi a0 a1 a2 a3 n0 n1 n2 n3 t0 t1 t2 t3 b q).of = false := by
  unfold outerHeadFi; exact nhead_of _ _ _ _ _ _ _ _ _ _ _ _

theorem outerHeadi_nat (a0 a1 a2 a3 n0 n1 n2 n3 t0 t1 t2 t3 b n0' : BitVec 64)
    (hn0 : (n0.toNat * n0'.toNat + 1) % 2 ^ 64 = 0) :
    let q := outerHeadX a0 t0 b * n0'
    let F := outerHeadFi a0 a1 a2 a3 n0 n1 n2 n3 t0 t1 t2 t3 b q
    F.w0 = 0 ∧
    v4 F.w0 F.w1 F.w2 F.w3 + 2 ^ 256 * (F.cA.toNat + F.cN.toNat + F.cf.toNat) =
      b.toNat * v4 a0 a1 a2 a3 + q.toNat * v4 n0 n1 n2 n3 + v4 t0 t1 t2 t3 ∧
    F.cN.toNat + F.cf.toNat < 2 ^ 64 := by
  intro q
  simp only [outerHeadFi]
  have p0 := adc_nat (mulLo b a0) t0 false
  generalize hP0 : adc (mulLo b a0) t0 false = P0 at *
  have c1 := adc_nat (mulHi b a0) (mulLo b a1) false
  generalize adc (mulHi b a0) (mulLo b a1) false = C1 at *
  have p1 := adc_nat C1.1 t1 P0.2
  generalize adc C1.1 t1 P0.2 = P1 at *
  have c2 := adc_nat (mulHi b a1) (mulLo b a2) C1.2
  generalize adc (mulHi b a1) (mulLo b a2) C1.2 = C2 at *
  have p2 := adc_nat C2.1 t2 P1.2
  generalize adc C2.1 t2 P1.2 = P2 at *
  have c3 := adc_nat (mulHi b a2) (mulLo b a3) C2.2
  generalize adc (mulHi b a2) (mulLo b a3) C2.2 = C3 at *
  have p3 := adc_nat C3.1 t3 P2.2
  generalize adc C3.1 t3 P2.2 = P3 at *
  have c4 := adc0_nat (mulHi b a3) C3.2
  generalize adc0 (mulHi b a3) C3.2 = C4 at *
  have p4 := adc0_nat C4.1 P3.2
  generalize adc0 C4.1 P3.2 = P4 at *
  have m0 := mul_toNat b a0; have m1 := mul_toNat b a1; have m2 := mul_toNat b a2; have m3 := mul_toNat b a3
  have mA : v4 P0.1 P1.1 P2.1 P3.1 + 2 ^ 256 * P4.1.toNat + 2 ^ 320 * (C4.2.toNat + P4.2.toNat) =
      b.toNat * v4 a0 a1 a2 a3 + v4 t0 t1 t2 t3 := by
    simp only [v4, Bool.toNat_false] at *
    zify at *
    linear_combination p0 + (2 : ℤ) ^ 64 * (c1 + p1) + (2 : ℤ) ^ 128 * (c2 + p2) + (2 : ℤ) ^ 192 * (c3 + p3) +
      (2 : ℤ) ^ 256 * (c4 + p4) + m0 + (2 : ℤ) ^ 64 * m1 + (2 : ℤ) ^ 128 * m2 + (2 : ℤ) ^ 192 * m3
  have hP := mul_v4_le b a0 a1 a2 a3
  have hT := v4_lt t0 t1 t2 t3
  have h5 : C4.2 = false ∧ P4.2 = false := by
    clear * - mA hP hT
    generalize b.toNat * v4 a0 a1 a2 a3 = P at *
    exact ⟨toNat_eq_zero (by omega), toNat_eq_zero (by omega)⟩
  rw [h5.1, h5.2] at mA
  have N := nhead_nat P0.1 P1.1 P2.1 P3.1 n0 n1 n2 n3 q false false P4.1
  have hz := nhead_w0 P0.1 P1.1 P2.1 P3.1 n0 n1 n2 n3 q false false P4.1
  rw [nhead_cA]
  have hq : q = P0.1 * n0' := by simp only [q, outerHeadX, hP0]
  generalize nhead P0.1 P1.1 P2.1 P3.1 n0 n1 n2 n3 q false false P4.1 = B at *
  simp only [Bool.toNat_false] at *
  have hw : B.w0 = 0 := by
    rw [hz, hq]; simpa using zero_word P0.1 n0 n0' hn0
  refine ⟨hw, ?_, ?_⟩
  · clear * - mA N
    generalize b.toNat * v4 a0 a1 a2 a3 = P at *
    generalize q.toNat * v4 n0 n1 n2 n3 = Q at *
    omega
  · have h1 := mul_v4_le q n0 n1 n2 n3
    have h2 := v4_lt P0.1 P1.1 P2.1 P3.1
    have h3 := v4_lt B.w0 B.w1 B.w2 B.w3
    clear * - N h1 h2 h3
    generalize q.toNat * v4 n0 n1 n2 n3 = Q at *
    omega

end rind.x86_64.mulx4xi
