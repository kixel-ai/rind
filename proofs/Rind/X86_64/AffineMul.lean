module
public import Rind.X86_64.AffineMont
public import Rind.X86_64.Mulx4xAsm
public import Rind.X86_64.Acct
@[expose] public section

/-! Running the multiplication helpers in the P-256 mixed additions.
The five-word accumulator rotates by one register after each cancellation. -/

namespace rind.x86_64.affine
open VG VG.X86_64 Rind.X86_64.Affine rind.x86_64.asm Words
open rind.x86_64.mul4x (wa)
open rind.x86_64.mulx4x (of_setReg of_setFlags of_arithFlags setWidth_zero32)
open rind.x86_64.acct (fold_mulLo fold_mulHi fold_mulHi')

set_option linter.unusedSimpArgs false
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

section
variable (g : VG.X86_64.State)
theorem syms_setReg (r : Reg) (v : W) : (g.setReg r v).syms = g.syms := rfl
theorem syms_execMul (r : Reg) : (execMul r g).syms = g.syms := rfl
theorem syms_arithFlags {n : Nat} (v : BitVec n) (c o : Bool) : (arithFlags g v c o).syms = g.syms := rfl
theorem syms_setFlags (a b c d : Option Bool) : (g.setFlags a b c d).syms = g.syms := rfl
end

theorem block_of_run {is : List Ins} {s t : S} {xs : List Leak} {P : S → Prop}
    (h : execBlock I is s = some (t, xs)) (hp : P t) :
    ∃ u, (∃ tr, execBlock I is s = some (u, tr)) ∧ P u := ⟨t, ⟨xs, h⟩, hp⟩

theorem adc_false (x y : W) : adc x y false = (x + y, carry x y) := by
  simp only [adc, zeroBit, add_zero', Bool.toNat_false, Nat.add_zero, carry]

theorem shift32 : ((32 : BitVec 32).signExtend 64).toNat % 64 = 32 := by decide

/-- Run the two different schedules with the same arithmetic vocabulary. -/
syntax "affine_block " "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| affine_block [$xs,*]) => `(tactic| (
    apply block_of_run
    · rw [execBlock_acc]
      mul4x_run [$xs,*, Rind.X86_64.Mem.ea, syms_setReg, syms_execMul, syms_arithFlags, syms_setFlags,
        execShift, execShiftx, ShiftxOp.var, VarShiftOp.eval, shift32, Ne, not_false_eq_true,
        show 1 ≤ (32 : Nat) by decide, show (32 : Nat) ≤ 63 by decide, show ¬ (32 : Nat) = 1 by decide,
        and_self, execMulx, execAdcx, execAdox, execAlu32, readSrc32, VG.X86_64.State.setReg32,
        setWidth_zero32, cf_setFlags, of_setReg, of_setFlags, of_arithFlags, fold_mulLo, fold_mulHi, fold_mulHi',
        Bool.toNat_false, zeroBit, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
      rfl
    · repeat' apply And.intro
      all_goals try refine Frame.mk (fun r hr => ?_) ?_ ?_ ?_ rfl
      all_goals try simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      all_goals simp only [gpr_setReg, mem_setReg, wr_setReg, xmm_setReg, others_setReg, gpr_arithFlags,
        mem_arithFlags, wr_arithFlags, xmm_arithFlags, others_arithFlags, gpr_setFlags, mem_setFlags, wr_setFlags,
        xmm_setFlags, others_setFlags, gpr_setMem, mem_setMem, wr_setMem, xmm_setMem, others_setMem, gpr_execMul,
        mem_execMul, wr_execMul, xmm_execMul, others_execMul, reduceCtorEq, ↓reduceIte, W, Addr, carry, Nat.reducePow, *]
      all_goals first | (with_reducible rfl) | rfl))

def working : List Reg :=
  [.rax, .rdx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

def afterA (s : S) : Wide :=
  ⟨⟨s.vg.gpr .r9, s.vg.gpr .r10, s.vg.gpr .r11, s.vg.gpr .r12⟩, s.vg.gpr .r13⟩

theorem firstQ_ok (s : S) (x y : Words) (p k a : Addr) (n : Nat)
    (rA : (⟨a,n⟩ : Region) ∈ s.vg.rd ++ s.vg.wr) (ha : (p - a).toNat + 32 ≤ n)
    (rN : (⟨k,200⟩ : Region) ∈ s.vg.rd ++ s.vg.wr) (hs : s.vg.syms polyName = k)
    (h14 : s.vg.mem.readW (wa k 1) 64 = 0xffffffff) (h15 : s.vg.mem.readW (wa k 3) 64 = 0xffffffff00000001)
    (hp : s.vg.gpr .rbx = p) (hx : s.vg.gpr .rax = x.a) (hb : s.vg.mem.readW (wa p 1) 64 = x.b)
    (hy : s.vg.gpr .r9 = y.a) (hy1 : s.vg.gpr .r10 = y.b) (hy2 : s.vg.gpr .r11 = y.c)
    (hy3 : s.vg.gpr .r12 = y.d) :
    ∃ t, (∃ tr, execBlock I (mulQ.take 33) s = some (t, tr)) ∧
      afterA t = (Row.firstQ x.a y).cancel ∧ t.vg.gpr .rax = x.b ∧
      t.vg.gpr .r14 = 0xffffffff ∧ t.vg.gpr .r15 = 0xffffffff00000001 ∧
      t.vg.mem = s.vg.mem ∧ Frame s t working := by
  unfold wa at h14 h15 hb
  simp only [afterA, working, Row.firstQ, mac, Row.cancel, Row.correction, chain, ↓adc_false, adc, modulus,
    zeroBit, add_zero', zero_add', Nat.add_zero, Bool.toNat_false, Nat.reducePow, decide_carry']
  affine_block [mulQ, hs, h14, h15, hp, hx, hb, hy, hy1, hy2, hy3]

theorem firstX_ok (s : S) (x y : Words) (p k a : Addr) (n : Nat)
    (rA : (⟨a,n⟩ : Region) ∈ s.vg.rd ++ s.vg.wr) (ha : (p - a).toNat + 32 ≤ n)
    (rN : (⟨k,200⟩ : Region) ∈ s.vg.rd ++ s.vg.wr) (hs : s.vg.syms polyName = k)
    (h15 : s.vg.mem.readW (wa k 3) 64 = 0xffffffff00000001)
    (hp : s.vg.gpr .rbx = p) (hx : s.vg.gpr .rdx = x.a) (hb : s.vg.mem.readW (wa p 1) 64 = x.b)
    (hy : s.vg.gpr .r9 = y.a) (hy1 : s.vg.gpr .r10 = y.b) (hy2 : s.vg.gpr .r11 = y.c)
    (hy3 : s.vg.gpr .r12 = y.d) :
    ∃ t, (∃ tr, execBlock I (mulX.take 21) s = some (t, tr)) ∧
      afterA t = (Row.firstX x.a y).cancel ∧ t.vg.gpr .rdx = x.b ∧
      t.vg.gpr .r14 = (32 : BitVec 32).signExtend 64 ∧ t.vg.gpr .r15 = 0xffffffff00000001 ∧
      t.vg.mem = s.vg.mem ∧ Frame s t working := by
  unfold wa at h15 hb
  simp only [afterA, working, Row.firstX, mac, Row.cancel, Row.correction, chain, ↓adc_false, adc, modulus,
    zeroBit, add_zero', zero_add', Nat.add_zero, Bool.toNat_false, Nat.reducePow, decide_carry']
  affine_block [mulX, hs, h15, hp, hx, hb, hy, hy1, hy2, hy3]

def midRegs : List Reg := [.rax, .rdx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13]

def afterB (s : S) : Wide :=
  ⟨⟨s.vg.gpr .r10, s.vg.gpr .r11, s.vg.gpr .r12, s.vg.gpr .r13⟩, s.vg.gpr .r8⟩

def afterC (s : S) : Wide :=
  ⟨⟨s.vg.gpr .r11, s.vg.gpr .r12, s.vg.gpr .r13, s.vg.gpr .r8⟩, s.vg.gpr .r9⟩

def mid (adx second : Bool) : List Ins :=
  if adx then (mulX.drop (if second then 47 else 21)).take 26
  else (mulQ.drop (if second then 71 else 33)).take 38

def ptr (adx : Bool) (q : Addr) := if adx then q - 128 else q

def k14 (adx : Bool) : W := if adx then (32 : BitVec 32).signExtend 64 else 0xffffffff

theorem base128 (q : Addr) : q - 128 + BitVec.ofNat 64 16 * 8#64 = q := by bv_decide
theorem off136 (q : Addr) : q - 128 + BitVec.ofNat 64 17 * 8#64 = wa q 1 := by bv_decide
theorem off144 (q : Addr) : q - 128 + BitVec.ofNat 64 18 * 8#64 = wa q 2 := by bv_decide
theorem off152 (q : Addr) : q - 128 + BitVec.ofNat 64 19 * 8#64 = wa q 3 := by bv_decide

/-- The two middle rows run the same schedule with a register rotation,
and preload the next word of X before the final ADC. -/
theorem mid_ok (adx second : Bool) (s : S) (t : Wide) (x : W) (y : Words) (p q a b : Addr) (n m : Nat)
    (rA : (⟨a,n⟩ : Region) ∈ s.vg.rd ++ s.vg.wr) (ha : (p - a).toNat + 32 ≤ n)
    (rB : (⟨b,m⟩ : Region) ∈ s.vg.rd ++ s.vg.wr) (hq : (q - b).toNat + 32 ≤ m)
    (hp : s.vg.gpr .rbx = p) (hs : s.vg.gpr .rsi = ptr adx q)
    (hx : s.vg.gpr (if adx then .rdx else .rax) = x)
    (hy : load s.vg.mem q = y) (h : (if second then afterB else afterA) s = t)
    (h14 : s.vg.gpr .r14 = k14 adx) (h15 : s.vg.gpr .r15 = 0xffffffff00000001) :
    ∃ u, (∃ tr, execBlock I (mid adx second) s = some (u, tr)) ∧
      (if second then afterC else afterB) u = (Row.nextRow adx x y t).cancel ∧
      u.vg.gpr (if adx then .rdx else .rax) = s.vg.mem.readW (wa p (if second then 3 else 2)) 64 ∧
      u.vg.mem = s.vg.mem ∧ Frame s u midRegs := by
  subst t y
  cases adx <;> cases second <;>
    simp only [ptr, k14, Bool.false_eq_true, ↓reduceIte] at hs hx h14 <;>
    simp only [mid, afterA, afterB, afterC, midRegs, load, wa, Row.nextRow, Bool.false_eq_true, ↓reduceIte,
      Row.nextQ, Row.nextX, Row.column, mac, acc, Row.cancel, Row.correction, chain, ↓adc_false, adc, modulus,
      zeroBit, add_zero', zero_add', Nat.add_zero, Bool.toNat_false, Nat.reducePow, decide_carry'] <;>
    affine_block [mulQ, mulX, hs, h14, h15, hp, hx, base128, off136, off144, off152, wa]

def lastRow (adx : Bool) : List Ins :=
  if adx then (mulX.drop 73).take 28 else (mulQ.drop 109).take 39

def afterD (s : S) : Wide := ⟨result s, s.vg.gpr .r10⟩

def saved (adx : Bool) (s : S) :=
  s.vg.gpr (if adx then .rbx else .rcx) = s.vg.gpr .r12 ∧
  s.vg.gpr (if adx then .rdx else .rbp) = s.vg.gpr .r13

def mulRegs : List Reg := .rbx :: working

theorem last_ok (adx : Bool) (s : S) (t : Wide) (x : W) (y : Words) (q k a : Addr) (n : Nat)
    (rA : (⟨a,n⟩ : Region) ∈ s.vg.rd ++ s.vg.wr) (hq : (q - a).toNat + 32 ≤ n)
    (rN : (⟨k,200⟩ : Region) ∈ s.vg.rd ++ s.vg.wr) (hk : s.vg.syms polyName = k)
    (hn : s.vg.mem.readW (wa k 1) 64 = 0xffffffff)
    (hs : s.vg.gpr .rsi = ptr adx q) (hx : s.vg.gpr (if adx then .rdx else .rax) = x)
    (hy : load s.vg.mem q = y) (h : afterC s = t)
    (h14 : s.vg.gpr .r14 = k14 adx) (h15 : s.vg.gpr .r15 = 0xffffffff00000001) :
    ∃ u, (∃ tr, execBlock I (lastRow adx) s = some (u, tr)) ∧
      afterD u = (Row.nextRow adx x y t).cancel ∧ saved adx u ∧
      u.vg.gpr .r14 = 0xffffffff ∧ u.vg.gpr .r15 = 0xffffffff00000001 ∧
      u.vg.mem = s.vg.mem ∧ Frame s u mulRegs := by
  subst t y
  unfold wa at hn
  cases adx <;>
    simp only [ptr, k14, Bool.false_eq_true, ↓reduceIte] at hs hx h14 <;>
    simp only [lastRow, afterC, afterD, result, saved, mulRegs, working, load, wa, Row.nextRow,
      Bool.false_eq_true, ↓reduceIte, Row.nextQ, Row.nextX, Row.column, mac, acc, Row.cancel, Row.correction,
      chain, ↓adc_false, adc, modulus, zeroBit, add_zero', zero_add', Nat.add_zero,
      Bool.toNat_false, Nat.reducePow, decide_carry'] <;>
    affine_block [mulQ, mulX, hs, h14, h15, hk, hn, hx, base128, off136, off144, off152, wa]

def mulTail (adx : Bool) : List Ins := if adx then mulX.drop 101 else mulQ.drop 148

theorem tail_ok (adx : Bool) (s : S) (p a : Addr) (n : Nat)
    (rT : (⟨a,n⟩ : Region) ∈ s.vg.wr) (ha : (p - a).toNat + 32 ≤ n)
    (hp : s.vg.gpr .rdi = p) (hs : saved adx s)
    (h14 : s.vg.gpr .r14 = 0xffffffff) (h15 : s.vg.gpr .r15 = 0xffffffff00000001) :
    ∃ t, (∃ tr, execBlock I (mulTail adx) s = some (t, tr)) ∧
      result t = (afterD s).finish ∧ t.vg.mem = store s.vg.mem p (afterD s).finish ∧
      Frame s t (.rbx :: midRegs) := by
  obtain ⟨h1,h2⟩ := hs
  cases adx <;>
    simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 <;>
    simp only [mulTail, afterD, Wide.finish, result, store, wa, reduce_eq, chain, sbb, modulus, midRegs,
      zeroBit, subZero, Bool.toNat_false, Nat.add_zero, Bool.false_eq_true, ↓reduceIte] <;>
    affine_block [mulQ, mulX, h14, h15, h1, h2, hp, cmov, VG.X86_64.eval, zeroBit, subZero, minusOne]

end rind.x86_64.affine
