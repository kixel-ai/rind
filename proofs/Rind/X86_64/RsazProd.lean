module
public import Rind.X86_64.RsazAsm
@[expose] public section

/-!
# Running RSAZ AVX2's products symbolically

What the proofs of `rsaz_1024_mul_avx2` and `rsaz_1024_sqr_avx2` share: lemmas that keep every vector register
as its four quadword lanes, two to a 128-bit half (`hi ++ lo`), through the instructions the products use, so
that `simp` reads each lane of a result as the operation on the operands' lanes; and the general-purpose
registers' products.
-/

open VG VG.X86_64 rind.x86_64.asm

namespace rind.x86_64.rsaz

/-! The lemmas below state appends at the widths `simp` leaves them in, `128` and `256` rather than `64 + 64`, so
that their left sides match after `Nat.reduceAdd` has run on a goal's types. -/

/-- Two quadwords as a 128-bit half, high first. -/
local notation:65 a:66 " ⧺ " b:66 => @HAppend.hAppend (BitVec 64) (BitVec 64) (BitVec 128) _ a b
/-- Two halves as a 256-bit register, high first. -/
local notation:65 a:66 " ⧻ " b:66 => @HAppend.hAppend (BitVec 128) (BitVec 128) (BitVec 256) _ a b

/-- A quadword's low doubleword, zero-extended: the operand `vpmuludq` takes of each lane. -/
def lo32 (x : BitVec 64) : BitVec 64 := (x.extractLsb' 0 32).setWidth 64

theorem lo32_toNat (x : BitVec 64) : (lo32 x).toNat = x.toNat % 2 ^ 32 := by
  simp only [lo32, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  exact Nat.mod_eq_of_lt (by omega)

theorem lo32_fold (x : BitVec 64) : (x.extractLsb' 0 32).setWidth 64 = lo32 x := rfl

theorem lo32_of_lt {x : BitVec 64} (h : x.toNat < 2 ^ 32) : (lo32 x).toNat = x.toNat := by
  rw [lo32_toNat, Nat.mod_eq_of_lt h]

/-- The Montgomery digit of a column `x`: `x · n0 mod 2^29`, as `imul` of the low doublewords and the `and` with
`2^29 - 1` compute it. -/
def qOf (x n : BitVec 64) : BitVec 64 := ((x.setWidth 32 * n.setWidth 32) &&& 0x1fffffff).setWidth 64

theorem qOf_fold (x n : BitVec 64) :
    ((((x.setWidth 32 * n.setWidth 32).setWidth 64).setWidth 32) &&& (536870911 : BitVec 32)).setWidth 64 =
      qOf x n := by
  simp only [qOf, BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by omega), BitVec.setWidth_eq]

theorem qOf_toNat (x n : BitVec 64) : (qOf x n).toNat = x.toNat * n.toNat % 2 ^ 29 := by
  have h : (0x1fffffff : BitVec 32).toNat = 2 ^ 29 - 1 := rfl
  simp only [qOf, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_mul, h, Nat.and_two_pow_sub_one_eq_mod]
  have d : 2 ^ 29 ∣ 2 ^ 32 := by norm_num
  rw [Nat.mod_mod_of_dvd _ d, Nat.mul_mod, Nat.mod_mod_of_dvd _ d, Nat.mod_mod_of_dvd _ d, ← Nat.mul_mod]
  exact Nat.mod_eq_of_lt (by omega)

theorem qOf_lt (x n : BitVec 64) : (qOf x n).toNat < 2 ^ 29 := by
  rw [qOf_toNat]; exact Nat.mod_lt _ (by norm_num)

/-- `vmovd` then `vpbroadcastq` of a digit: each lane is the digit. -/
theorem bcast_qOf (x n : BitVec 64) : (((qOf x n).setWidth 32).setWidth 128).extractLsb' 0 64 = qOf x n := by
  have := qOf_lt x n
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, Nat.shiftRight_zero]
  omega

section
variable (u v : BitVec 64)

theorem ext_lo : (u ⧺ v).extractLsb' 0 64 = v := BitVec.extractLsb'_append_eq_right
theorem ext_hi : (u ⧺ v).extractLsb' 64 64 = u := BitVec.extractLsb'_append_eq_left

theorem ext_lo32 : (u ⧺ v).extractLsb' 0 32 = v.extractLsb' 0 32 :=
  BitVec.extractLsb'_append_eq_of_add_le (by omega)

theorem ext_hi32 : (u ⧺ v).extractLsb' 64 32 = u.extractLsb' 0 32 :=
  BitVec.extractLsb'_append_eq_of_le (by omega)
end

theorem toNat_app128 (a b : BitVec 64) : (a ⧺ b).toNat = a.toNat * 2 ^ 64 + b.toNat :=
  BitVec.toNat_append_eq_mul_add a b

theorem toNat_app256 (x y : BitVec 128) : (x ⧻ y).toNat = x.toNat * 2 ^ 128 + y.toNat :=
  BitVec.toNat_append_eq_mul_add x y

theorem and_app128 (a b c d : BitVec 64) : (a ⧺ b) &&& (c ⧺ d) = (a &&& c) ⧺ (b &&& d) :=
  BitVec.and_append

/-- Proves an equation of appends and extracts of quadwords by their values. -/
macro "lanes_nat" : tactic =>
  `(tactic| (apply BitVec.eq_of_toNat_eq
             simp only [toNat_app128, toNat_app256, BitVec.toNat_append_eq_mul_add, BitVec.extractLsb'_toNat, BitVec.toNat_setWidth]
             simp only [Nat.shiftRight_eq_div_pow, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, Nat.div_one,
               Nat.pow_zero]
             omega))

section
variable (a b c d : BitVec 64)

/-- `permQwords`' result's low half. -/
theorem ext4_lo : ((a ⧺ b) ⧻ (c ⧺ d)).extractLsb' 0 128 = c ⧺ d := by
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt; lanes_nat

/-- `permQwords`' result's high half. -/
theorem ext4_hi : ((a ⧺ b) ⧻ (c ⧺ d)).extractLsb' 128 128 = a ⧺ b := by
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt; lanes_nat

theorem q256_0 : qword256 ((a ⧺ b) ⧻ (c ⧺ d)) 0 = d := by
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt; simp only [qword256]; lanes_nat

theorem q256_1 : qword256 ((a ⧺ b) ⧻ (c ⧺ d)) 1 = c := by
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt; simp only [qword256]; lanes_nat

theorem q256_2 : qword256 ((a ⧺ b) ⧻ (c ⧺ d)) 2 = b := by
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt; simp only [qword256]; lanes_nat

theorem q256_3 : qword256 ((a ⧺ b) ⧻ (c ⧺ d)) 3 = a := by
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt; simp only [qword256]; lanes_nat
end

section
variable (x : BitVec 64)

/-- `vmovq`'s zero-extended quadword's lanes. -/
theorem q256_z0 : qword256 ((0 : BitVec 128) ⧻ ((0 : BitVec 64) ⧺ x)) 0 = x := by
  have := x.isLt; have h1 : (0 : BitVec 128).toNat = 0 := rfl; have h2 : (0 : BitVec 64).toNat = 0 := rfl
  apply BitVec.eq_of_toNat_eq
  simp only [qword256, toNat_app256, toNat_app128, BitVec.extractLsb'_toNat, h1, h2, Nat.shiftRight_eq_div_pow,
    Nat.reducePow, Nat.reduceMul]
  omega
theorem q256_z1 : qword256 ((0 : BitVec 128) ⧻ ((0 : BitVec 64) ⧺ x)) 1 = 0 := by
  have := x.isLt; have h1 : (0 : BitVec 128).toNat = 0 := rfl; have h2 : (0 : BitVec 64).toNat = 0 := rfl
  apply BitVec.eq_of_toNat_eq
  simp only [qword256, toNat_app256, toNat_app128, BitVec.extractLsb'_toNat, h1, h2, Nat.shiftRight_eq_div_pow,
    Nat.reducePow, Nat.reduceMul]
  omega
theorem q256_z2 : qword256 ((0 : BitVec 128) ⧻ ((0 : BitVec 64) ⧺ x)) 2 = 0 := by
  have := x.isLt; have h1 : (0 : BitVec 128).toNat = 0 := rfl; have h2 : (0 : BitVec 64).toNat = 0 := rfl
  apply BitVec.eq_of_toNat_eq
  simp only [qword256, toNat_app256, toNat_app128, BitVec.extractLsb'_toNat, h1, h2, Nat.shiftRight_eq_div_pow,
    Nat.reducePow, Nat.reduceMul]
  omega
theorem q256_z3 : qword256 ((0 : BitVec 128) ⧻ ((0 : BitVec 64) ⧺ x)) 3 = 0 := by
  have := x.isLt; have h1 : (0 : BitVec 128).toNat = 0 := rfl; have h2 : (0 : BitVec 64).toNat = 0 := rfl
  apply BitVec.eq_of_toNat_eq
  simp only [qword256, toNat_app256, toNat_app128, BitVec.extractLsb'_toNat, h1, h2, Nat.shiftRight_eq_div_pow,
    Nat.reducePow, Nat.reduceMul]
  omega
end

/-- `vpermq` by `0x93`: each lane takes the one below it, lane 0 the top. -/
theorem permQwords_93 (x : BitVec 256) :
    permQwords x 0x93 = (qword256 x 2 ⧺ qword256 x 1) ⧻ (qword256 x 0 ⧺ qword256 x 3) := by
  have e : permQwords x 0x93 = qword256 x 2 ++ qword256 x 1 ++ qword256 x 0 ++ qword256 x 3 := by
    simp only [permQwords]; rfl
  rw [e]
  have := (qword256 x 0).isLt; have := (qword256 x 1).isLt; have := (qword256 x 2).isLt
  have := (qword256 x 3).isLt
  lanes_nat

section
variable (u1 u0 v1 v0 : BitVec 64)

theorem dword_app0 : dword (u1 ⧺ u0) 0 = u0.extractLsb' 0 32 := by
  have := u1.isLt; have := u0.isLt; simp only [dword]; lanes_nat
theorem dword_app2 : dword (u1 ⧺ u0) 2 = u1.extractLsb' 0 32 := by
  have := u1.isLt; have := u0.isLt; simp only [dword]; lanes_nat

/-- `vpblendd` by `3`'s low half: the low quadword from the second source. -/
theorem blend3 : blendDwords (u1 ⧺ u0) (v1 ⧺ v0) ((0x03 : BitVec 8).extractLsb' 0 4) = u1 ⧺ v0 := by
  have := u1.isLt; have := u0.isLt; have := v1.isLt; have := v0.isLt
  simp only [blendDwords, ofDwords, dword]
  simp (config := { decide := true }) only [BitVec.getLsbD, ite_true, ite_false, Bool.true_eq, Bool.false_eq]
  lanes_nat

/-- `vpblendd` by `3`'s high half: both quadwords from the first source. -/
theorem blend3_hi : blendDwords (u1 ⧺ u0) (v1 ⧺ v0) ((0x03 : BitVec 8).extractLsb' 4 4) = u1 ⧺ u0 := by
  have := u1.isLt; have := u0.isLt; have := v1.isLt; have := v0.isLt
  simp only [blendDwords, ofDwords, dword]
  simp (config := { decide := true }) only [BitVec.getLsbD, ite_true, ite_false, Bool.true_eq, Bool.false_eq]
  lanes_nat

/-- `vpblendd` by `0xfc`'s low half: the low quadword from the first source. -/
theorem blendFC : blendDwords (u1 ⧺ u0) (v1 ⧺ v0) ((0xfc : BitVec 8).extractLsb' 0 4) = v1 ⧺ u0 := by
  have := u1.isLt; have := u0.isLt; have := v1.isLt; have := v0.isLt
  simp only [blendDwords, ofDwords, dword]
  simp (config := { decide := true }) only [BitVec.getLsbD, ite_true, ite_false, Bool.true_eq, Bool.false_eq]
  lanes_nat

/-- `vpblendd` by `0xfc`'s high half: both quadwords from the second source. -/
theorem blendFC_hi : blendDwords (u1 ⧺ u0) (v1 ⧺ v0) ((0xfc : BitVec 8).extractLsb' 4 4) = v1 ⧺ v0 := by
  have := u1.isLt; have := u0.isLt; have := v1.isLt; have := v0.isLt
  simp only [blendDwords, ofDwords, dword]
  simp (config := { decide := true }) only [BitVec.getLsbD, ite_true, ite_false, Bool.true_eq, Bool.false_eq]
  lanes_nat

end

/-- Word `k` of a 32-byte write, read back. -/
theorem readW_writeW256 (m : Mem) (a : Addr) (v : BitVec 256) (k : Nat) (hk : k < 4) :
    (m.writeW a v).readW (a + BitVec.ofNat 64 (8 * k)) 64 = qword256 v k := by
  have h := readW_extract (m.writeW a v) a 256 (8 * k) 8 (by norm_num) (by omega)
  rw [readW_writeW_self' m a v (by norm_num) (by norm_num)] at h
  rw [← h]; simp only [qword256]; congr 1; omega

theorem readW_writeW256_0 (m : Mem) (a : Addr) (v : BitVec 256) : (m.writeW a v).readW a 64 = qword256 v 0 := by
  have h := readW_writeW256 m a v 0 (by norm_num)
  simpa using h

/-- The rounds' count `c`, decremented by `dec r14d`. -/
theorem dec_count (c : Nat) (h1 : 1 ≤ c) (h9 : c ≤ 9) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 c) - 1) = BitVec.ofNat 64 (c - 1) := by
  interval_cases c <;> rfl

/-- `dec r14d`'s zero flag: whether the count was 1. -/
theorem dec_zf (c : Nat) (h1 : 1 ≤ c) (h9 : c ≤ 9) :
    (BitVec.setWidth 32 (BitVec.ofNat 64 c) - 1 == 0) = decide (c = 1) := by
  interval_cases c <;> rfl

/-- A register's four quadword lanes, low first. -/
def lanes (g : VG.X86_64.State) (r : XReg) (i : Nat) : BitVec 64 := qword256 (g.ymm r) i

theorem xmm_lanes (g : VG.X86_64.State) (r : XReg) : g.xmm r = lanes g r 1 ++ lanes g r 0 := by
  have := (g.xmm r).isLt; have := (g.ymmHi r).isLt
  apply BitVec.eq_of_toNat_eq
  simp only [lanes, VG.X86_64.State.ymm, qword256, BitVec.toNat_append_eq_mul_add, BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow]
  omega

theorem ymmHi_lanes (g : VG.X86_64.State) (r : XReg) : g.ymmHi r = lanes g r 3 ++ lanes g r 2 := by
  have := (g.xmm r).isLt; have := (g.ymmHi r).isLt
  apply BitVec.eq_of_toNat_eq
  simp only [lanes, VG.X86_64.State.ymm, qword256, BitVec.toNat_append_eq_mul_add, BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow]
  omega

theorem zero_add64 (x : BitVec 64) : (0 : BitVec 64) + x = x := BitVec.zero_add x

/-- A lane kept: its register's halves are as they were. -/
theorem lane_keep {g g' : VG.X86_64.State} {r : XReg} (hx : g'.xmm r = g.xmm r) (hh : g'.ymmHi r = g.ymmHi r)
    (i : Nat) : lanes g' r i = lanes g r i := by
  simp only [lanes, VG.X86_64.State.ymm, hx, hh]

/-- Two blocks in turn. -/
theorem execBlock_app {a b : List Ins} {s s₁ s₂ : S} {t₁ t₂ : List Leak} (h₁ : execBlock I a s = some (s₁, t₁))
    (h₂ : execBlock I b s₁ = some (s₂, t₂)) : execBlock I (a ++ b) s = some (s₂, t₁ ++ t₂) := by
  rw [execBlock_append, h₁]; simp [h₂]

/-- A write over one as wide at the same address. -/
theorem writeW_writeW {w : Nat} (m : Mem) (a : Addr) (v v' : BitVec w) :
    (m.writeW a v).writeW a v' = m.writeW a v' := by
  funext x
  simp only [Mem.writeW, Mem.write]
  split_ifs <;> rfl

/-- `n` limbs of 29 bits, from words `8 i` bytes in. -/
def limbs (w : Nat → BitVec 64) : Nat → Nat
  | 0 => 0
  | n + 1 => limbs w n + (w (8 * n)).toNat * 2 ^ (29 * n)

/-! ## A lane's arithmetic

`E` is what the products compute in a quadword lane or a general-purpose register, over leaves each with an upper
bound: `E.bv` the machine's value, `E.nat` its value without wrapping, and `E.ub` a bound on that. `E.sound`
gives `E.bv`'s value as `E.nat` when no intermediate value can wrap (`E.fits`, a computation on the bounds alone),
so a block's results, which `simp` leaves as `E.bv` of a term by definition, have their values and bounds by
evaluation. -/

inductive E where
  /-- A value `x`, at most `b`. -/
  | leaf (x : BitVec 64) (b : Nat)
  | add (a b : E)
  /-- `imul`'s 64-bit product. -/
  | mul (a b : E)
  /-- `vpmuludq`'s product of the low doublewords. -/
  | mul32 (a b : E)
  /-- A shift right by a limb's 29 bits. -/
  | shr (a : E)
  /-- The low limb's 29 bits. -/
  | mask (a : E)
  /-- The Montgomery digit of `a` by `n0`. -/
  | q (a : E) (n : BitVec 64)

namespace E

def bv : E → BitVec 64
  | leaf x _ => x
  | add a b => a.bv + b.bv
  | mul a b => a.bv * b.bv
  | mul32 a b => lo32 a.bv * lo32 b.bv
  | shr a => a.bv >>> 29
  | mask a => a.bv &&& 0x1fffffff
  | q a n => qOf a.bv n

def nat : E → Nat
  | leaf x _ => x.toNat
  | add a b => a.nat + b.nat
  | mul a b => a.nat * b.nat
  | mul32 a b => a.nat * b.nat
  | shr a => a.nat / 2 ^ 29
  | mask a => a.nat % 2 ^ 29
  | q a n => a.nat * n.toNat % 2 ^ 29

/-- A bound on `nat`, with literal constants, so that `simp`'s literal arithmetic evaluates it. -/
def ub : E → Nat
  | leaf _ b => b
  | add a b => a.ub + b.ub
  | mul a b => a.ub * b.ub
  | mul32 a b => a.ub * b.ub
  | shr a => a.ub / 536870912
  | mask a => if a.ub < 536870911 then a.ub else 536870911
  | q _ _ => 536870911

/-- No intermediate value wraps, given the leaves' bounds. -/
def fits : E → Bool
  | leaf _ _ => true
  | add a b => a.fits && b.fits && decide (a.ub + b.ub < 18446744073709551616)
  | mul a b => a.fits && b.fits && decide (a.ub * b.ub < 18446744073709551616)
  | mul32 a b => a.fits && b.fits && decide (a.ub < 4294967296) && decide (b.ub < 4294967296)
  | shr a => a.fits
  | mask a => a.fits
  | q a _ => a.fits

/-- The leaves are within their bounds. -/
def ok : E → Prop
  | leaf x b => x.toNat ≤ b
  | add a b => a.ok ∧ b.ok
  | mul a b => a.ok ∧ b.ok
  | mul32 a b => a.ok ∧ b.ok
  | shr a => a.ok
  | mask a => a.ok
  | q a _ => a.ok

theorem sound : ∀ e : E, e.ok → e.fits = true → e.bv.toNat = e.nat ∧ e.nat ≤ e.ub
  | leaf x b, h, _ => ⟨rfl, h⟩
  | add a b, ⟨ha, hb⟩, hf => by
    simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at hf
    obtain ⟨⟨fa, fb⟩, hlt⟩ := hf
    obtain ⟨ea, la⟩ := sound a ha fa; obtain ⟨eb, lb⟩ := sound b hb fb
    simp only [bv, nat, ub, BitVec.toNat_add, ea, eb]
    exact ⟨Nat.mod_eq_of_lt (by omega), by omega⟩
  | mul a b, ⟨ha, hb⟩, hf => by
    simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at hf
    obtain ⟨⟨fa, fb⟩, hlt⟩ := hf
    obtain ⟨ea, la⟩ := sound a ha fa; obtain ⟨eb, lb⟩ := sound b hb fb
    have hm : a.nat * b.nat ≤ a.ub * b.ub := Nat.mul_le_mul la lb
    simp only [bv, nat, ub, BitVec.toNat_mul, ea, eb]
    exact ⟨Nat.mod_eq_of_lt (by omega), hm⟩
  | mul32 a b, ⟨ha, hb⟩, hf => by
    simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at hf
    obtain ⟨⟨⟨fa, fb⟩, hla⟩, hlb⟩ := hf
    obtain ⟨ea, la⟩ := sound a ha fa; obtain ⟨eb, lb⟩ := sound b hb fb
    have hm : a.nat * b.nat ≤ a.ub * b.ub := Nat.mul_le_mul la lb
    have hm' : a.nat * b.nat < 2 ^ 64 :=
      calc a.nat * b.nat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
        _ < 2 ^ 64 := by norm_num
    simp only [bv, nat, ub, BitVec.toNat_mul, lo32_toNat, ea, eb]
    rw [Nat.mod_eq_of_lt (a := a.nat) (by omega), Nat.mod_eq_of_lt (a := b.nat) (by omega)]
    exact ⟨Nat.mod_eq_of_lt hm', hm⟩
  | shr a, ha, hf => by
    obtain ⟨ea, la⟩ := sound a ha hf
    refine ⟨?_, Nat.div_le_div_right la⟩
    simp only [bv, nat, BitVec.toNat_ushiftRight, ea, Nat.shiftRight_eq_div_pow, Nat.reducePow]
  | mask a, ha, hf => by
    obtain ⟨ea, la⟩ := sound a ha hf
    have h : (0x1fffffff : BitVec 64).toNat = 2 ^ 29 - 1 := rfl
    refine ⟨?_, ?_⟩
    · simp only [bv, nat, BitVec.toNat_and, ea, h, Nat.and_two_pow_sub_one_eq_mod]
    · have := Nat.mod_lt a.nat (show 0 < 2 ^ 29 by norm_num); have := Nat.mod_le a.nat (2 ^ 29)
      simp only [nat, ub]; split <;> omega
  | q a n, ha, hf => by
    obtain ⟨ea, _⟩ := sound a ha hf
    refine ⟨?_, ?_⟩
    · simp only [bv, nat, qOf_toNat, ea]
    · have := Nat.mod_lt (a.nat * n.toNat) (show 0 < 2 ^ 29 by norm_num); simp only [nat, ub]; omega

theorem toNat_zero64 : (0 : BitVec 64).toNat = 0 := rfl

theorem toNat_bv (e : E) (h : e.ok) (hf : e.fits = true) : e.bv.toNat = e.nat := (sound e h hf).1

theorem toNat_of {x : BitVec 64} {e : E} (h : x = e.bv) (hok : e.ok) (hf : e.fits = true) : x.toNat = e.nat :=
  h ▸ toNat_bv e hok hf

theorem bv_le (e : E) (b : Nat) (h : e.ok) (hf : e.fits = true) (hb : e.ub ≤ b) : e.bv.toNat ≤ b := by
  rw [toNat_bv e h hf]; exact le_trans (sound e h hf).2 hb

theorem nat_lt (e : E) (b : Nat) (h : e.ok) (hf : e.fits = true) (hb : e.ub < b) : e.nat < b :=
  lt_of_le_of_lt (sound e h hf).2 hb

/-- A carry out of a limb: its value is the limb's 29 bits plus the carry's weight. -/
theorem carry (x : E) : 2 ^ 29 * x.shr.nat + x.mask.nat = x.nat := Nat.div_add_mod _ _

/-- Montgomery's step: a column plus its digit's multiple of `n`'s lowest limb `n0`, with `k` the digit's
multiplier `-n0⁻¹ mod 2^29`, is a multiple of `2^29`. -/
theorem mont (x : E) (k n0 : BitVec 64) (b : Nat) (hk : (k.toNat * n0.toNat + 1) % 2 ^ 29 = 0) :
    2 ^ 29 * (x.add ((x.q k).mul (.leaf n0 b))).shr.nat = (x.add ((x.q k).mul (.leaf n0 b))).nat := by
  simp only [nat]
  apply Nat.mul_div_cancel'
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
  have : x.nat + x.nat * k.toNat * n0.toNat = x.nat * (k.toNat * n0.toNat + 1) := by ring
  rw [this, Nat.mul_mod, hk, Nat.mul_zero, Nat.zero_mod]

end E

end rind.x86_64.rsaz
