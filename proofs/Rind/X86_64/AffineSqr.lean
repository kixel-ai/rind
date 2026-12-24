module
public import Rind.X86_64.AffineSquare
public import Rind.X86_64.AffineProduct
@[expose] public section

/-! Execution of the two local P-256 squaring helpers. -/

namespace rind.x86_64.affine
open VG VG.X86_64 Rind.X86_64.Affine rind.x86_64.asm Words
open rind.x86_64.mul4x (wa)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000

def sqrRegs : List Reg := .rsi :: working

def low (s : S) : Words :=
  ⟨s.vg.gpr .r8, s.vg.gpr .r9, s.vg.gpr .r10, s.vg.gpr .r11⟩

def upper (s : S) : Words :=
  ⟨s.vg.gpr .r12, s.vg.gpr .r13, s.vg.gpr .r14, s.vg.gpr .r15⟩

def squareHead (adx : Bool) : List Ins := if adx then sqrX.take 48 else sqrQ.take 63

def preShift (adx : Bool) (s : S) (x : Words) : Prop :=
  if adx then s.vg.gpr .rsi = (32 : BitVec 32).signExtend 64 ∧
    s.vg.gpr .rdx = 0xffffffff00000001 ∧ s.vg.gpr .rcx = x.a <<< 32 ∧ s.vg.gpr .rax = x.a >>> 32
  else s.vg.gpr .rsi = 0xffffffff ∧ s.vg.gpr .rax = x.a

theorem of_high (x y : W) (c : Bool) :
    decide (18446744073709551616 ≤ (mulHi x y).toNat + (0 : W).toNat + c.toNat) = false :=
  Cross.high x y c

theorem squareHead_ok (adx : Bool) (s : S) (x : Words) (p k a : Addr) (n : Nat)
    (rA : (⟨a,n⟩ : Region) ∈ s.vg.rd ++ s.vg.wr) (ha : (p - a).toNat + 32 ≤ n)
    (rN : (⟨k,200⟩ : Region) ∈ s.vg.rd ++ s.vg.wr) (hk : s.vg.syms polyName = k)
    (hn1 : s.vg.mem.readW (wa k 1) 64 = 0xffffffff) (hn3 : s.vg.mem.readW (wa k 3) 64 = 0xffffffff00000001)
    (hp : s.vg.gpr .rsi = ptr adx p) (hm : load s.vg.mem p = x)
    (hx : s.vg.gpr (if adx then .rdx else .rax) = x.a)
    (hb : s.vg.gpr .r14 = x.b) (hc : s.vg.gpr .r15 = x.c) (hd : s.vg.gpr .r8 = x.d) :
    ∃ t, (∃ tr, execBlock I (squareHead adx) s = some (t, tr)) ∧
      low t = (Cross.square adx x).lo ∧ upper t = (Cross.square adx x).hi ∧
      preShift adx t (Cross.square adx x).lo ∧ t.vg.gpr .rbp = 0xffffffff00000001 ∧
      t.vg.mem = s.vg.mem ∧ Frame s t sqrRegs := by
  have m0 : s.vg.mem.readW p 64 = x.a := congrArg Words.a hm
  have m1 : s.vg.mem.readW (wa p 1) 64 = x.b := congrArg Words.b hm
  have m2 : s.vg.mem.readW (wa p 2) 64 = x.c := congrArg Words.c hm
  have m3 : s.vg.mem.readW (wa p 3) 64 = x.d := congrArg Words.d hm
  unfold wa at m1 m2 m3 hn1 hn3
  cases adx <;>
    simp only [ptr, Bool.false_eq_true, ↓reduceIte] at hp hx <;>
    simp only [squareHead, preShift, low, upper, Cross.square, Cross.baseline, Cross.accelerated, Cross.diagonal,
      Cross.addHigh, Cross.twice, Bool.false_eq_true, ↓reduceIte, sqrRegs, working, mac, acc,
      ↓adc_false, adc, zeroBit, add_zero', zero_add', Nat.add_zero, Bool.toNat_false, Nat.reducePow, decide_carry'] <;>
    affine_block [sqrQ, sqrX, hp, hx, hb, hc, hd, m0, m1, m2, m3, hk, hn1, hn3,
      base128, off136, off144, off152, wa, of_high]

def squareRed (adx : Bool) : List Ins :=
  if adx then (sqrX.drop 48).take 26 else (sqrQ.drop 63).take 38

def reduced (adx : Bool) (s : S) : Words :=
  ⟨s.vg.gpr .r8, s.vg.gpr .r9, s.vg.gpr .r10, s.vg.gpr (if adx then .r11 else .rdx)⟩

def redRegs : List Reg := [.rax, .rcx, .rdx, .r8, .r9, .r10, .r11]

theorem mulLo_modulus (x : W) : mulLo 0xffffffff00000001 x = mulLo x 0xffffffff00000001 := by
  unfold mulLo
  rw [Nat.mul_comm]

theorem mulHi_modulus (x : W) : mulHi 0xffffffff00000001 x = mulHi x 0xffffffff00000001 := by
  unfold mulHi
  rw [Nat.mul_comm]

theorem squareRed_ok (adx : Bool) (s : S) (x : Words)
    (hx : low s = x) (hp : preShift adx s x) (hb : s.vg.gpr .rbp = 0xffffffff00000001) :
    ∃ t, (∃ tr, execBlock I (squareRed adx) s = some (t, tr)) ∧
      reduced adx t = x.red4 ∧ upper t = upper s ∧ t.vg.mem = s.vg.mem ∧ Frame s t redRegs := by
  subst x
  cases adx
  · obtain ⟨hs,ha⟩ := hp
    simp only [squareRed, reduced, low, upper, redRegs, Bool.false_eq_true, ↓reduceIte, red4, Words.cancel,
      lowRow, Row.cancel, Row.correction, chain, ↓adc_false, adc, modulus, zeroBit, add_zero', zero_add',
      Nat.add_zero, Bool.toNat_false, Nat.reducePow, decide_carry']
    simp only [low] at ha
    affine_block [sqrQ, ha, hb]
  · obtain ⟨hs,hd,hc,ha⟩ := hp
    simp only [squareRed, reduced, low, upper, redRegs, ↓reduceIte, red4, Words.cancel,
      lowRow, Row.cancel, Row.correction, chain, ↓adc_false, adc, modulus, zeroBit, add_zero', zero_add',
      Nat.add_zero, Bool.toNat_false, Nat.reducePow, decide_carry']
    simp only [low] at hc ha
    affine_block [sqrX, hs, hd, hc, ha, mulHi_modulus, mulLo_modulus]

def squareTail (adx : Bool) : List Ins := if adx then sqrX.drop 74 else sqrQ.drop 101

theorem squareTail_ok (adx : Bool) (s : S) (o k a : Addr) (n : Nat)
    (rT : (⟨a,n⟩ : Region) ∈ s.vg.wr) (ho : (o - a).toNat + 32 ≤ n)
    (rN : (⟨k,200⟩ : Region) ∈ s.vg.rd ++ s.vg.wr) (hk : s.vg.syms polyName = k)
    (hn1 : s.vg.mem.readW (wa k 1) 64 = 0xffffffff)
    (hd : s.vg.gpr .rdi = o) (hs : s.vg.gpr .rsi = k14 adx) (hb : s.vg.gpr .rbp = 0xffffffff00000001) :
    ∃ t, (∃ tr, execBlock I (squareTail adx) s = some (t, tr)) ∧
      upper t = (sumWide (upper s) (reduced adx s)).finish ∧
      t.vg.mem = store s.vg.mem o (sumWide (upper s) (reduced adx s)).finish ∧ Frame s t sqrRegs := by
  unfold wa at hn1
  cases adx <;>
    simp only [k14, Bool.false_eq_true, ↓reduceIte] at hs <;>
    simp only [squareTail, upper, reduced, store, wa, sumWide, Wide.finish, reduce_eq, sqrRegs, working,
      Bool.false_eq_true, ↓reduceIte, chain, ↓adc_false, adc, sbb, modulus, zeroBit, subZero, add_zero',
      zero_add', Nat.add_zero, Bool.toNat_false, Nat.reducePow, decide_carry'] <;>
    affine_block [sqrQ, sqrX, hk, hn1, hd, hs, hb, cmov, VG.X86_64.eval, subZero, minusOne]

theorem square_parts (adx : Bool) :
    (if adx then sqrX else sqrQ) = squareHead adx ++ squareRed adx ++ squareTail adx := by
  cases adx <;> rfl

/-- A square reads all its input words before writing, including for an
in-place call. Cross.output_val gives the value on reduced inputs. -/
theorem sqr_ok (adx : Bool) (s : S) (x : Words) (p o k a src : Addr) (n len : Nat)
    (rA : (⟨src,len⟩ : Region) ∈ s.vg.rd ++ s.vg.wr) (ha : (p - src).toNat + 32 ≤ len)
    (rT : (⟨a,n⟩ : Region) ∈ s.vg.wr)
    (ho : (o - a).toNat + 32 ≤ n)
    (rN : (⟨k,200⟩ : Region) ∈ s.vg.rd ++ s.vg.wr) (hk : s.vg.syms polyName = k)
    (hn1 : s.vg.mem.readW (wa k 1) 64 = 0xffffffff) (hn3 : s.vg.mem.readW (wa k 3) 64 = 0xffffffff00000001)
    (hp : s.vg.gpr .rsi = ptr adx p) (hd : s.vg.gpr .rdi = o) (hm : load s.vg.mem p = x)
    (hx : s.vg.gpr (if adx then .rdx else .rax) = x.a)
    (hb : s.vg.gpr .r14 = x.b) (hc : s.vg.gpr .r15 = x.c) (hi : s.vg.gpr .r8 = x.d) :
    ∃ t, (∃ tr, execBlock I (if adx then sqrX else sqrQ) s = some (t, tr)) ∧
      upper t = Cross.output adx x ∧ t.vg.mem = store s.vg.mem o (Cross.output adx x) ∧ Frame s t sqrRegs := by
  obtain ⟨s₁,e₁,l,h,ps,b,m₁,f₁⟩ := squareHead_ok adx s x p k src len rA
    ha rN hk hn1 hn3 hp hm hx hb hc hi
  obtain ⟨s₂,e₂,r,u,m₂,f₂⟩ := squareRed_ok adx s₁ _ l ps b
  have f := f₁.trans (f₂.mono (by decide))
  have rs : s₁.vg.gpr .rsi = k14 adx := by cases adx <;> exact ps.1
  obtain ⟨s₃,e₃,v,m₃,f₃⟩ := squareTail_ok adx s₂ o k a n (by rw [f.wr]; exact rT) ho
    (by rw [f.wr, f.rd]; exact rN) (by rw [syms_frame f, hk]) (by rw [m₂,m₁,hn1])
    ((f.gpr _ (by decide)).trans hd) ((f₂.gpr _ (by decide)).trans rs) ((f₂.gpr _ (by decide)).trans b)
  rw [r, u, h] at v m₃
  rw [m₂, m₁] at m₃
  refine ⟨s₃, ?_, v, m₃, f.trans f₃⟩
  rw [square_parts]
  exact append_run (append_run e₁ e₂) e₃

end rind.x86_64.affine
