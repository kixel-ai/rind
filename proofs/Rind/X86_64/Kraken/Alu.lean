module
public import Rind.X86_64.Kraken.State

@[expose] public section
namespace Rind.X86_64.Ground

open VG.X86_64 (AluOp arithFlags addOverflow subOverflow)

theorem Related.flags {s : Cpu} {k : MachineData} (h : Related s k) {w}
    (v : BitVec w) (cf of af : Bool) :
    Related (arithFlags s v cf of)
      { k with status := .from_result v ⟨cf, af, of⟩ } :=
  { h with
    cf := fun _ e => Option.some.inj e
    of := fun _ e => Option.some.inj e
    zf := fun _ e => Option.some.inj e
    sf := fun _ e => Option.some.inj e }

/-- Kraken compares the signed result with the unbounded expression.
VG compares sign bits. Include incoming carry and borrow at both widths. -/
theorem addFlags {w : Nat} (hw : w = 32 ∨ w = 64) (a b : BitVec w) (c : Bool) :
    let v := a + b + BitVec.ofNat w c.toNat
    (v.unsigned != a.unsigned + b.unsigned + (c.toNat : Int)) =
      decide (2^w ≤ a.toNat + b.toNat + c.toNat) ∧
    (v.signed != a.signed + b.signed + (c.toNat : Int)) = addOverflow a b v := by
  have ha := a.isLt
  have hb := b.isLt
  rcases hw with rfl | rfl <;> cases c <;> dsimp only <;> constructor <;>
    apply Bool.eq_iff_iff.mpr <;>
    simp only [BitVec.unsigned, BitVec.signed, addOverflow, BitVec.msb_eq_decide,
      BitVec.toInt_eq_toNat_cond, BitVec.toNat_add, BitVec.toNat_ofNat, Bool.toNat_true, Bool.toNat_false,
      Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, ne_eq, decide_eq_decide] <;>
    (repeat' split) <;> omega

theorem subFlags {w : Nat} (hw : w = 32 ∨ w = 64) (a b : BitVec w) (c : Bool) :
    let v := a - b - BitVec.ofNat w c.toNat
    (v.unsigned != a.unsigned - b.unsigned - (c.toNat : Int)) =
      decide (a.toNat < b.toNat + c.toNat) ∧
    (v.signed != a.signed - b.signed - (c.toNat : Int)) = subOverflow a b v := by
  have ha := a.isLt
  have hb := b.isLt
  rcases hw with rfl | rfl <;> cases c <;> dsimp only <;> constructor <;>
    apply Bool.eq_iff_iff.mpr <;>
    simp only [BitVec.unsigned, BitVec.signed, subOverflow, BitVec.msb_eq_decide,
      BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub, BitVec.toNat_ofNat, Bool.toNat_true, Bool.toNat_false,
      Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, ne_eq, decide_eq_decide] <;>
    (repeat' split) <;> omega

/-- The immediate encoded for a 64-bit operation is sign-extended. Objdump
prints the same bits unsigned on a 32-bit operation. -/
def immediate (w : Width) (v : BitVec 32) : ConstExpr :=
  .int64 (.ofBitVec (if w = .W64 then v.signExtend 64 else v.setWidth 64))

inductive Input where
  | reg (r : Gpr)
  | imm (v : BitVec 32)

def Input.src : Input → VG.X86_64.Src
  | .reg r => .reg r
  | .imm v => .imm v

def Input.operand (w : Width) : Input → Operand w
  | .reg r => .reg (g r w)
  | .imm v => .imm (immediate w v)

def aluOp (op : AluOp) (w : Width) (d : Gpr) (r : Operand w) : _root_.Instr :=
  .regular .W64 w <| match op with
  | .add => .add (.reg (g d w)) r
  | .adc => .adc (.reg (g d w)) r
  | .sub => .sub (.reg (g d w)) r
  | .sbb => .sbb (.reg (g d w)) r
  | .and => .and (.reg (g d w)) r
  | .or => .or (.reg (g d w)) r
  | .xor => .xor (.reg (g d w)) r
  | .cmp => .cmp (.reg (g d w)) r
  | .test => .test (.reg (g d w)) r

def alu (op : AluOp) (w : Width) (d : Gpr) (r : Input) : _root_.Instr :=
  aluOp op w d (r.operand w)

theorem Related.write32 {s : Cpu} {k : MachineData} (h : Related s k) (r : Gpr) (v : BitVec 32) :
    Related (s.setReg32 r v) (k.setReg (g r .W32) v) := h.write r (v.setWidth 64)

theorem aluInput (wide : Bool) (op : AluOp) (d : Gpr) (r : Input) :
    Refines (if wide then .alu op d r.src else .alu32 op d r.src)
      (alu op (if wide then .W64 else .W32) d r) := by
  intro s t k h e
  have trim (v : BitVec 32) : (v.setWidth 64).setWidth 32 = v := by simp
  let w := if wide then 64 else 32
  have hw : w = 32 ∨ w = 64 := by cases wide <;> simp [w]
  let a := (s.gpr d).setWidth w
  let b : BitVec w := match r with
    | .reg a => (s.gpr a).setWidth w
    | .imm v => if wide then (v.signExtend 64).setWidth w else v.setWidth w
  have fadd := addFlags hw a b false
  have fsub := subFlags hw a b false
  simp [Bool.toNat] at fadd fsub
  cases wide <;> cases r <;> cases op <;>
    simp only [↓reduceIte, Bool.false_eq_true, Input.src, VG.X86_64.exec, VG.X86_64.execAlu,
      VG.X86_64.execAlu32, VG.X86_64.readSrc, VG.X86_64.readSrc32, Option.bind_some,
      Option.some.injEq, Option.map_eq_some_iff] at e
  all_goals
    try obtain ⟨c, hc, e⟩ := e
        have carry := h.cf c hc
        have fadc := addFlags hw a b c
        have fsbb := subFlags hw a b c
    subst t
    refine ⟨rfl, rfl, ?_⟩
    intro _ p
    simp only [alu, aluOp, Input.operand, immediate, ConstExpr.interp!, BitVec.truncate,
      Int64.toBitVec_ofBitVec, ↓reduceIte, Bool.false_eq_true, reduceCtorEq,
      Instr.interp, Kraken.Effects.All, Operation.interp, Operand.interp,
      RegOrMem.interp, MachineData.set, h.read, true_and]
    try erw [trim]
    try intro af
    try rw [carry]
    try erw [BitVec.add_comm b a, Int.add_comm b.unsigned a.unsigned, Int.add_comm b.signed a.signed]
    try erw [fadd.1, fadd.2]
    try erw [fsub.1, fsub.2]
    try erw [fadc.1, fadc.2]
    try erw [fsbb.1, fsbb.2]
    try rw [← BitVec.ofNat_toNat (x := BitVec.ofBool c), BitVec.toNat_ofBool]
    try refine ⟨rfl, rfl, ?_⟩
    try first | apply Related.write32 | apply Related.write
    apply h.flags

end Rind.X86_64.Ground
