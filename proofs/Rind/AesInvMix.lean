module
public import Rind.Aes
@[expose] public section

/-!
# `InvMixColumns` through `MixColumns`

The 32-bit bitsliced AES builds `InvMixColumns` as `MixColumns` after a
`[05 00 04 00]` step. This proves that against FIPS 197's `InvMixColumns`,
on any target.
-/

namespace rind.vale

/-- The `[05 00 04 00]` step: each byte `a` of a column becomes
`04·(a ⊕ a') ⊕ a`, where `a'` is the byte two rows on. -/
def mul05Columns (q : Quad32) : Quad32 := ofBytes fun i =>
  let a k := byte q (i / 4 * 4 + (i % 4 + k) % 4)
  xtime (xtime (a 0 ^^^ a 2)) ^^^ a 0

private def m05 (x y : BitVec 8) : BitVec 8 := xtime (xtime (x ^^^ y)) ^^^ x

/-- Whether `gfMul · c` is `f` on every byte. -/
def gfMulAgrees (c : BitVec 8) (f : BitVec 8 → BitVec 8) : Bool :=
  (List.range 256).all fun n => gfMul (BitVec.ofNat 8 n) c == f (BitVec.ofNat 8 n)

theorem gfMul_of_agrees {c : BitVec 8} {f : BitVec 8 → BitVec 8} (h : gfMulAgrees c f = true) (a : BitVec 8) :
    gfMul a c = f a := by
  rw [gfMulAgrees, List.all_eq_true] at h
  have := h a.toNat (by simp only [List.mem_range]; omega)
  simpa using this

/-! `InvMixColumns`'s constants as sums of powers of `xtime`. -/

theorem gfMul_0e : gfMulAgrees 0x0e fun a => xtime (xtime (xtime a)) ^^^ xtime (xtime a) ^^^ xtime a := by
  decide +kernel
theorem gfMul_0b : gfMulAgrees 0x0b fun a => xtime (xtime (xtime a)) ^^^ xtime a ^^^ a := by decide +kernel
theorem gfMul_0d : gfMulAgrees 0x0d fun a => xtime (xtime (xtime a)) ^^^ xtime (xtime a) ^^^ a := by
  decide +kernel
theorem gfMul_09 : gfMulAgrees 0x09 fun a => xtime (xtime (xtime a)) ^^^ a := by decide +kernel

private theorem invMix_column (a0 a1 a2 a3 : BitVec 8) :
    gfMul a0 0x0e ^^^ gfMul a1 0x0b ^^^ gfMul a2 0x0d ^^^ gfMul a3 0x09 =
      xtime (m05 a0 a2) ^^^ xtime (m05 a1 a3) ^^^ m05 a1 a3 ^^^ m05 a2 a0 ^^^ m05 a3 a1 := by
  rw [gfMul_of_agrees gfMul_0e, gfMul_of_agrees gfMul_0b, gfMul_of_agrees gfMul_0d, gfMul_of_agrees gfMul_09]
  simp only [m05, xtime]
  bv_decide

/-- `InvMixColumns` is `MixColumns` after the `[05 00 04 00]` step:
`[0e 0b 0d 09]` is `[02 03 01 01]` times `[05 00 04 00]`, as circulants. -/
theorem invMixColumns_eq_mix (q : Quad32) : invMixColumns q = mixColumns (mul05Columns q) := by
  apply eq_of_byte_eq
  intro i hi
  rw [invMixColumns_eq, mixColumns_eq, fips197InvMixColumns, fips197MixColumns, byte_ofBytes _ hi,
    byte_ofBytes _ hi]
  simp (disch := omega) only [mul05Columns, byte_ofBytes]
  have h := invMix_column (byte q (i / 4 * 4 + (i % 4 + 0) % 4)) (byte q (i / 4 * 4 + (i % 4 + 1) % 4))
    (byte q (i / 4 * 4 + (i % 4 + 2) % 4)) (byte q (i / 4 * 4 + (i % 4 + 3) % 4))
  simp only [m05] at h
  rw [h]
  interval_cases i <;> rfl

end rind.vale
