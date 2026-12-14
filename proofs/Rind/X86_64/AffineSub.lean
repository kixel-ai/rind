module
public import Rind.X86_64.AffineField
public import Rind.X86_64.Mul4xRun
public import Rind.X86_64.Mulx4xModel
public import RindIsa.X86_64.Affine
@[expose] public section

/-! The four subtraction helpers in the P-256 mixed additions. They keep
the low four words of a subtraction, adding back P-256 on a borrow. -/

namespace rind.x86_64.affine
open VG VG.X86_64 Rind.X86_64.Affine rind.spec rind.x86_64.asm

abbrev W := BitVec 64

structure Words where
  a : W
  b : W
  c : W
  d : W

namespace Words

def val (x : Words) : Nat :=
  x.a.toNat + 2^64 * x.b.toNat + 2^128 * x.c.toNat + 2^192 * x.d.toNat

theorem lt (x : Words) : x.val < 2^256 := by
  unfold val
  omega

def modulus : Words := ⟨-1, 0xffffffff, 0, 0xffffffff00000001⟩

theorem modulus_val : modulus.val = p256 := by decide +kernel

export mulx4x (adc adc_nat)

def sbb (x y : W) (c : Bool) : W × Bool :=
  (x - y - (BitVec.ofBool c).setWidth 64, decide (x.toNat < y.toNat + c.toNat))

def chain (f : W → W → Bool → W × Bool) (x y : Words) : Words × Bool :=
  let a := f x.a y.a false
  let b := f x.b y.b a.2
  let c := f x.c y.c b.2
  let d := f x.d y.d c.2
  (⟨a.1, b.1, c.1, d.1⟩, d.2)

theorem sbb_nat (x y : W) (c : Bool) :
    (sbb x y c).1.toNat + y.toNat + c.toNat = x.toNat + 2^64 * (sbb x y c).2.toNat := by
  simp only [sbb, BitVec.toNat_sub, ofBool_toNat]
  have := c.toNat_le
  by_cases h : x.toNat < y.toNat + c.toNat <;> simp only [h, decide_true, decide_false, Bool.toNat_true, Bool.toNat_false] <;> omega

theorem add_nat (x y : Words) :
    (chain adc x y).1.val + 2^256 * (chain adc x y).2.toNat = x.val + y.val := by
  have ha := adc_nat x.a y.a false
  have hb := adc_nat x.b y.b (adc x.a y.a false).2
  have hc := adc_nat x.c y.c (adc x.b y.b (adc x.a y.a false).2).2
  have hd := adc_nat x.d y.d (adc x.c y.c (adc x.b y.b (adc x.a y.a false).2).2).2
  simp only [val, chain, Bool.toNat_false] at *
  omega

theorem sub_nat (x y : Words) :
    (chain sbb x y).1.val + y.val = x.val + 2^256 * (chain sbb x y).2.toNat := by
  have ha := sbb_nat x.a y.a false
  have hb := sbb_nat x.b y.b (sbb x.a y.a false).2
  have hc := sbb_nat x.c y.c (sbb x.b y.b (sbb x.a y.a false).2).2
  have hd := sbb_nat x.d y.d (sbb x.c y.c (sbb x.b y.b (sbb x.a y.a false).2).2).2
  simp only [val, chain, Bool.toNat_false] at *
  omega

def sub (x y : Words) : Words :=
  let d := chain sbb x y
  if d.2 then (chain adc d.1 modulus).1 else d.1

theorem sub_val (x y : Words) (hx : x.val < p256) (hy : y.val < p256) :
    (x.sub y).val = nist.sub p256 x.val y.val := by
  have hs := sub_nat x y
  have ha := add_nat (chain sbb x y).1 modulus
  rw [modulus_val] at ha
  have hd := lt (chain sbb x y).1
  have hc := (chain adc (chain sbb x y).1 modulus).2.toNat_le
  have ht := lt (chain adc (chain sbb x y).1 modulus).1
  rw [nist.sub, Nat.mod_eq_of_lt hy]
  unfold sub
  cases hb : (chain sbb x y).2 <;>
    simp only [hb, Bool.toNat_false, Bool.toNat_true, Bool.false_eq_true, ↓reduceIte, p256] at * <;> omega

end Words

/-- The multiplier and the subtraction helpers all return these four words. -/
def result (s : S) : Words :=
  ⟨s.vg.gpr .r12, s.vg.gpr .r13, s.vg.gpr .r8, s.vg.gpr .r9⟩

def lhs (s : S) : Words :=
  ⟨s.vg.gpr .rax, s.vg.gpr .rbp, s.vg.gpr .rcx, s.vg.gpr .r10⟩

def subClobbers : List Reg := [.rax, .rbp, .rcx, .r10, .r11, .r12, .r13, .r8, .r9]

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

open Words

theorem cmov (cc : Cond) (dst src : Reg) (s : VG.X86_64.State) :
    execCmov cc dst (.reg src) s = (VG.X86_64.eval cc s).map fun c =>
      s.setReg dst (if c then s.gpr src else s.gpr dst) := by
  simp only [execCmov, readSrc, Option.bind_some]
  cases VG.X86_64.eval cc s with
  | none => rfl
  | some c =>
    cases c
    · have h : (fun r : Reg => if r = dst then s.gpr dst else s.gpr r) = s.gpr := by
        funext r
        split <;> simp_all
      simp [VG.X86_64.State.setReg, h]
    · rfl

private theorem maskZero (c : Bool) :
    (((0 : W) - (BitVec.ofBool c).setWidth 64) == 0) = !c := by cases c <;> rfl

private theorem maskBit (c : Bool) :
    ((0 : W) - (BitVec.ofBool c).setWidth 64).getLsbD 0 = c := by cases c <;> rfl

theorem subZero (x : W) : x - 0 = x := BitVec.sub_zero _

theorem minusOne : (-1 : BitVec 32).signExtend 64 = (-1 : W) := by decide

theorem zeroBit : (BitVec.ofBool false).setWidth 64 = 0 := by decide

private theorem sub_eq (x y : Words) :
    x.sub y =
    let d := chain sbb x y
    let a := (chain adc d.1 modulus).1
    ⟨if d.2 then a.a else d.1.a, if d.2 then a.b else d.1.b,
     if d.2 then a.c else d.1.c, if d.2 then a.d else d.1.d⟩ := by
  simp only [Words.sub]
  split <;> rfl

theorem sub_ok (adx : Bool) (s : S)
    (h14 : s.vg.gpr .r14 = 0xffffffff) (h15 : s.vg.gpr .r15 = 0xffffffff00000001) :
    ∃ t, execBlock I (if adx then subX else subQ) s = some (t, []) ∧
      result t = (lhs s).sub (result s) ∧ t.vg.mem = s.vg.mem ∧ Frame s t subClobbers := by
  cases adx <;>
    simp only [sub_eq, result, lhs, chain, sbb, adc, modulus, zeroBit, subZero,
      add_zero', Nat.reducePow, decide_carry', Bool.toNat_false, Nat.add_zero, Bool.false_eq_true, ↓reduceIte, subClobbers] <;>
    mul4x_block [subX, subQ, h14, h15, cmov, VG.X86_64.eval, zf_setReg, zf_arithFlags,
      cf_setFlags, zeroBit, subZero, BitVec.sub_self, Bool.toNat_false, BitVec.and_self,
      maskZero, maskBit, Bool.not_not, Nat.reduceLT, minusOne]

open rind.x86_64.mul4x (wa)

def load (m : VG.Mem) (p : Addr) : Words :=
  ⟨m.readW p 64, m.readW (wa p 1) 64, m.readW (wa p 2) 64, m.readW (wa p 3) 64⟩

def store (m : VG.Mem) (p : Addr) (w : Words) : VG.Mem :=
  (((m.writeW p w.a).writeW (wa p 1) w.b).writeW (wa p 2) w.c).writeW (wa p 3) w.d

def accesses (p : Addr) : List Leak :=
  [.addr p, .addr (wa p 1), .addr (wa p 2), .addr (wa p 3)]

private theorem cmovNeg (c : Bool) (x y : W) :
    (if (!c) then x else y) = if c then y else x := by cases c <;> rfl

/-- The memory operand is consumed before the first store, so the two
addresses may alias. Both pointers can be offsets into the stack frame. -/
theorem subFrom_ok (adx : Bool) (s : S) (p q : Addr) (a t : Region)
    (rA : a ∈ s.vg.rd ++ s.vg.wr) (rT : t ∈ s.vg.wr)
    (ha : (p - a.base).toNat + 32 ≤ a.len) (ht : (q - t.base).toNat + 32 ≤ t.len)
    (hp : s.vg.gpr .rbx = p) (hq : s.vg.gpr .rdi = q)
    (h14 : s.vg.gpr .r14 = 0xffffffff) (h15 : s.vg.gpr .r15 = 0xffffffff00000001) :
    ∃ u, execBlock I (if adx then subFromX else subFromQ) s = some (u, accesses p ++ accesses q) ∧
      result u = (result s).sub (load s.vg.mem p) ∧
      u.vg.mem = store s.vg.mem q ((result s).sub (load s.vg.mem p)) ∧ Frame s u subClobbers := by
  obtain ⟨ab, al⟩ := a
  obtain ⟨tb, tl⟩ := t
  simp only at ha ht
  cases adx <;>
    simp only [sub_eq, result, load, store, chain, sbb, adc, modulus, zeroBit, subZero,
      add_zero', Nat.reducePow, decide_carry', Bool.toNat_false, Nat.add_zero, Bool.false_eq_true, ↓reduceIte, subClobbers] <;>
    mul4x_block [subFromX, subFromQ, h14, h15, hp, hq, cmov, VG.X86_64.eval, zf_setReg, zf_arithFlags,
      zf_setMem, cf_setFlags, zeroBit, subZero, BitVec.sub_self, Bool.toNat_false, BitVec.and_self,
      maskZero, maskBit, Bool.not_not, Nat.reduceLT, minusOne, cmovNeg]

namespace Words

/-- The last subtraction in a product, a square or the inline doubling.
The fifth word participates in the borrow, but is never stored. -/
def reduce (x : Words) (hi : W) : Words :=
  let d := chain sbb x modulus
  if (sbb hi 0 d.2).2 then x else d.1

theorem reduce_val (x : Words) (hi : W) (h : x.val + 2^256 * hi.toNat < 2 * p256) :
    (reduce x hi).val = (x.val + 2^256 * hi.toNat) % p256 := by
  have hs := sub_nat x modulus
  rw [modulus_val] at hs
  have h₁ := x.lt
  have h₂ := (chain sbb x modulus).1.lt
  have h₃ := (chain sbb x modulus).2.toNat_le
  have hz : (0 : W).toNat = 0 := rfl
  simp only [reduce, sbb, hz, BitVec.toNat_zero, Nat.zero_add, decide_eq_true_eq]
  unfold p256 at *
  split
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

theorem reduce_eq (x : Words) (hi : W) :
    reduce x hi =
    let d := chain sbb x modulus
    let b := (sbb hi 0 d.2).2
    ⟨if b then x.a else d.1.a, if b then x.b else d.1.b,
     if b then x.c else d.1.c, if b then x.d else d.1.d⟩ := by
  simp only [reduce]
  split <;> rfl

def double (x : Words) : Words :=
  let d := chain adc x x
  reduce d.1 ((BitVec.ofBool d.2).setWidth 64)

theorem double_val (x : Words) (h : x.val < p256) : x.double.val = 2 * x.val % p256 := by
  have he := add_nat x x
  rw [double, two_mul, reduce_val] <;> rw [ofBool_toNat, he]
  omega

/-- A four-word Montgomery quotient witness suffices for the common
reduction at the end of the multiply and square helpers. -/
theorem mont_val (x y m t : Words) (hi : W) (hx : x.val < p256) (hy : y.val < p256)
    (he : 2^256 * (t.val + 2^256 * hi.toNat) = x.val * y.val + m.val * p256) :
    (reduce t hi).val = p256RInv * x.val * y.val % p256 := by
  have hxy := Nat.mul_lt_mul'' hx hy
  have hm := Nat.mul_lt_mul_of_pos_right m.lt (show 0 < p256 by decide)
  have ht : t.val + 2^256 * hi.toNat < 2 * p256 := by
    have hp : p256 < 2^256 := by decide
    have hpp := Nat.mul_lt_mul_of_pos_right hp (show 0 < p256 by decide)
    omega
  rw [reduce_val t hi ht, ← ZMod.val_natCast, ← ZMod.val_natCast]
  have h := congrArg (fun n : Nat => (n : F)) he
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero, Nat.cast_pow, Nat.cast_ofNat] at h ⊢
  rw [mul_assoc (p256RInv : F), ← h, ← mul_assoc, mul_comm (p256RInv : F), inverse, one_mul]

end Words

/-- Doubling W also sets up the next register subtraction with R² from
the stack, where R is the difference of the scaled Y coordinates. -/
theorem twice_ok (s : S) (p : Addr) (n : Nat)
    (rA : (⟨p, n⟩ : Region) ∈ s.vg.rd ++ s.vg.wr) (hn : 224 ≤ n)
    (hp : s.vg.gpr .rsp = p)
    (h14 : s.vg.gpr .r14 = 0xffffffff) (h15 : s.vg.gpr .r15 = 0xffffffff00000001) :
    ∃ u, execBlock I twice s = some (u, accesses (wa p 24)) ∧
      result u = (result s).double ∧ lhs u = load s.vg.mem (wa p 24) ∧
      u.vg.mem = s.vg.mem ∧ Frame s u (.rsi :: subClobbers) := by
  simp only [double, reduce_eq, result, lhs, load, chain, sbb, adc, modulus, zeroBit, subZero,
    add_zero', Nat.reducePow, decide_carry', Bool.toNat_false, Nat.add_zero, subClobbers]
  apply ex_of_eq
  · rw [execBlock_acc]
    mul4x_run [twice, h14, h15, hp, cmov, VG.X86_64.eval, zeroBit, subZero, minusOne]
    rfl
  · simp only [accesses, wa, ea_comb, BitVec.reduceAdd]
  · repeat' apply And.intro
    all_goals try refine Frame.mk (fun r hr => ?_) ?_ ?_ ?_ rfl
    all_goals try simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    all_goals simp only [gpr_setReg, mem_setReg, wr_setReg, xmm_setReg, others_setReg,
          gpr_arithFlags, mem_arithFlags, wr_arithFlags, xmm_arithFlags, others_arithFlags,
          gpr_setFlags, mem_setFlags, wr_setFlags, xmm_setFlags, others_setFlags, reduceCtorEq, ↓reduceIte, carry, Nat.reducePow, wa, ea_comb, BitVec.reduceAdd, *]
    rfl

end rind.x86_64.affine
