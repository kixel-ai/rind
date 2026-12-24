module

public import Kraken.X64.Semantics
public import Kraken.OmniSemantics
public import RindIsa.X86_64

/-!
# Register-only steps of the x86_64 models

The input is the instruction that VG or RindIsa encodes. Kraken starts at
the assembly AST. Its instruction span and label environment are arbitrary.
Use its own universal postcondition, including *all* choices for undefined
flags. A successful model step must fall through and preserve both memories.
-/

@[expose] public section

namespace Rind.X86_64.Ground

abbrev Gpr := VG.X86_64.Reg
abbrev Xmm := VG.X86_64.XReg
abbrev Cpu := VG.X86_64.State

/-- VG numbers registers in ModR/M order, Kraken in a different order. -/
def reg : Gpr → Reg64
  | .rax => .rax | .rcx => .rcx | .rdx => .rdx | .rbx => .rbx
  | .rsp => .rsp | .rbp => .rbp | .rsi => .rsi | .rdi => .rdi
  | .r8 => .r8 | .r9 => .r9 | .r10 => .r10 | .r11 => .r11
  | .r12 => .r12 | .r13 => .r13 | .r14 => .r14 | .r15 => .r15

/-- The low sixteen SIMD registers. -/
def vec : Xmm → RegMm
  | .xmm0 => .mm0 | .xmm1 => .mm1 | .xmm2 => .mm2 | .xmm3 => .mm3
  | .xmm4 => .mm4 | .xmm5 => .mm5 | .xmm6 => .mm6 | .xmm7 => .mm7
  | .xmm8 => .mm8 | .xmm9 => .mm9 | .xmm10 => .mm10 | .xmm11 => .mm11
  | .xmm12 => .mm12 | .xmm13 => .mm13 | .xmm14 => .mm14 | .xmm15 => .mm15

/-- The sixteen additional registers named by EVEX. -/
def high : VG.X86_64.HReg → RegMm
  | .xmm16 => .mm16 | .xmm17 => .mm17 | .xmm18 => .mm18 | .xmm19 => .mm19
  | .xmm20 => .mm20 | .xmm21 => .mm21 | .xmm22 => .mm22 | .xmm23 => .mm23
  | .xmm24 => .mm24 | .xmm25 => .mm25 | .xmm26 => .mm26 | .xmm27 => .mm27
  | .xmm28 => .mm28 | .xmm29 => .mm29 | .xmm30 => .mm30 | .xmm31 => .mm31

/-- VG may forget a flag, but any value it uses must agree with Kraken. -/
structure Related (s : Cpu) (k : MachineData) : Prop where
  gpr : ∀ r, k.regs.get64 (reg r) = s.gpr r
  zmm : ∀ r, k.zmms.get512 (vec r) = s.zmm r
  upper : ∀ r, k.zmms.get512 (high r) = s.zmmHiH r ++ s.ymmH r
  cf : ∀ b, s.cf = some b → k.status.cf = b
  of : ∀ b, s.of = some b → k.status.of = b
  zf : ∀ b, s.zf = some b → k.status.zf = b
  sf : ∀ b, s.sf = some b → k.status.sf = b

/-- Interpretation of a fall-through instruction at any location. -/
def Step (i : _root_.Instr) (k : MachineData) (t : Cpu) : Prop :=
  ∀ [Kraken.Labels] (p : Std.Rco Int64),
    (i.interp k p (fun a => .done ⟨a, p.upper⟩) (fun pc a => .done ⟨a, pc⟩)).All
      (fun a => a.pc = p.upper ∧ a.data.dmem = k.dmem ∧ a.data.df = k.df ∧ Related t a.data)

/-- A successful VG step implies the Kraken postcondition. -/
def Refines (i : VG.X86_64.Instr) (j : _root_.Instr) : Prop :=
  ∀ ⦃s t k⦄, Related s k → VG.X86_64.exec i s = some t →
    (t.mem, t.rd, t.wr) = (s.mem, s.rd, s.wr) ∧ t.mxcsr = s.mxcsr ∧ Step j k t

/-- RindIsa also has stack bounds and opmask registers absent from Kraken. -/
def RindRefines (i : Instr) (j : _root_.Instr) : Prop :=
  ∀ ⦃s t : State⦄ ⦃k⦄, Related s.vg k → exec i s = some t →
    t.lo = s.lo ∧ t.k = s.k ∧
    (t.vg.mem, t.vg.rd, t.vg.wr) = (s.vg.mem, s.vg.rd, s.vg.wr) ∧ t.vg.mxcsr = s.vg.mxcsr ∧ Step j k t.vg

theorem Refines.lift {i j} (h : Refines i j) : RindRefines (.vg i) j := by
  intro s t k r e
  simp only [exec, Option.map_eq_some_iff] at e
  obtain ⟨g, hg, rfl⟩ := e
  exact ⟨rfl, rfl, h r hg⟩

abbrev g (r : Gpr) (w : Width := .W64) := Reg.low (reg r) w
abbrev x (r : Xmm) := AvxReg.xmm (vec r)

variable {s : Cpu} {k : MachineData}

theorem Related.read (h : Related s k) (r : Gpr) (w : Width) :
    k.regs.get (g r w) = (s.gpr r).setWidth w.bits := by
  simp [Reg64s.get, g, Reg.base, Reg.offset, BitVec.drop, BitVec.take, h.gpr]
  exact (BitVec.setWidth_eq_extractLsb' (by cases w <;> decide)).symm

theorem Related.read64 (h : Related s k) (r : Gpr) :
    k.regs.get (g r) = s.gpr r := h.read r .W64 |>.trans (by simp)

theorem Related.write (h : Related s k) (r : Gpr) (v : BitVec 64) :
    Related (s.setReg r v) (k.setReg (g r) v) := by
  refine { h with gpr := fun a => ?_ }
  change (k.regs.set64 (reg r) v).get64 (reg a) = if a = r then v else s.gpr a
  rw [← h.gpr]
  cases a <;> cases r <;> rfl

theorem Related.readX (h : Related s k) (r : Xmm) :
    k.zmms.get (x r) = s.xmm r := by
  simp [RegZmms.get, AvxReg.base, h.zmm, VG.X86_64.State.zmm, VG.X86_64.State.ymm,
    BitVec.take]
  rw [BitVec.extractLsb'_append_eq_of_add_le (by decide), BitVec.extractLsb'_append_eq_right]

set_option exponentiation.threshold 512 in
theorem Related.writeX (h : Related s k) (r : Xmm) (v : BitVec 128) :
    Related (s.setXmm r v) (k.setAvxLegacyReg (x r) v) := by
  have low (a : Xmm) :
      (k.zmms.setLegacy (x r) v).get512 (vec a) =
        if a = r then (k.zmms.get512 (vec r)).replaceLow v else k.zmms.get512 (vec a) := by
    cases r <;> cases a <;> rfl
  refine { h with zmm := fun a => ?_, upper := fun a => ?_ }
  · change (k.zmms.setLegacy (x r) v).get512 (vec a) = _
    rw [low, h.zmm, h.zmm]
    by_cases e : a = r <;> simp [e, VG.X86_64.State.zmm, VG.X86_64.State.ymm,
      VG.X86_64.State.setXmm, BitVec.replaceLow, BitVec.drop]
    have assoc (b : BitVec 128) :
        s.zmmHi r ++ (s.ymmHi r ++ b) = (s.zmmHi r ++ s.ymmHi r) ++ b :=
      BitVec.append_assoc' (x₁ := s.zmmHi r) (x₂ := s.ymmHi r) (x₃ := b)
    rw [assoc, assoc, BitVec.extractLsb'_append_eq_left]
  · rw [← show s.zmmHiH a ++ s.ymmH a = (s.setXmm r v).zmmHiH a ++ (s.setXmm r v).ymmH a from rfl,
        ← h.upper]
    cases r <;> cases a <;> rfl

end Rind.X86_64.Ground
