module
public import ArmPilot.Link
import Std.Tactic.BVDecide

@[expose] public section
namespace ArmPilot
open VG.AArch64

/-- Both relocation sites refer to the same static and register. -/
theorem symbol_layout (d : Reg) (name : String) (o : Nat) :
    Rind.AArch64.layout (.block [.vg (.adrSym d name)]) o =
      some ([0x90000000 ||| d.index, 0x91000000 ||| d.index <<< 5 ||| d.index],
        [⟨4 * o, "R_AARCH64_ADR_PREL_PG_HI21", name, 0⟩, ⟨4 * (o+1), "R_AARCH64_ADD_ABS_LO12_NC", name, 0⟩]) ∧
    printer.symLines (.adrSym d name) = some [.sym s!"adrp {d.name .x}, " .page name,
      .sym s!"add {d.name .x}, {d.name .x}, " .pageOff name] ∧
    (0x90000000 ||| d.index) < 2^32 ∧ (0x91000000 ||| d.index <<< 5 ||| d.index) < 2^32 := by
  have := reg_lt d
  refine ⟨rfl, rfl, ?_, ?_⟩
  · repeat' first | apply Nat.or_lt_two_pow | omega
  · rw [Nat.shiftLeft_eq]
    repeat' first | apply Nat.or_lt_two_pow | omega

/-- Both sites carry the same byte addend, including when it crosses a page. -/
theorem adrOffset_layout (d : Reg) (name : String) (off o : Nat) :
    Rind.AArch64.layout (.block [.adrOffset d name off]) o =
      some ([0x90000000 ||| d.index, 0x91000000 ||| d.index <<< 5 ||| d.index],
        [⟨4 * o, "R_AARCH64_ADR_PREL_PG_HI21", name, off⟩,
         ⟨4 * (o+1), "R_AARCH64_ADD_ABS_LO12_NC", name, off⟩]) ∧
    (0x90000000 ||| d.index) < 2^32 ∧ (0x91000000 ||| d.index <<< 5 ||| d.index) < 2^32 :=
  ⟨rfl, (symbol_layout d name o).2.2⟩

def page (p : VG.Addr) := p &&& ~~~4095
def delta (pc p : VG.Addr) := (p >>> 12) - (pc >>> 12)

/-- The linker inserts the low two and high nineteen bits of the signed
page delta in ADRP and the unsigned byte offset in ADD, without relaxation. -/
def adrpWord (d : Reg) (q : BitVec 21) : BitVec 32 :=
  .ofNat 32 (0x90000000 ||| d.index) |||
    (q.setWidth 32 <<< 29) ||| ((q.setWidth 32 >>> 2) <<< 5)

def loWord (d : Reg) (v : BitVec 12) : BitVec 32 :=
  .ofNat 32 (0x91000000 ||| d.index <<< 5 ||| d.index) ||| (v.setWidth 32 <<< 10)

private theorem adrp (d : Reg) (a : Machine) (p : VG.Addr)
    (fits : ((delta a.pc p).setWidth 21).signExtend 64 = delta a.pc p) :
    step execute (adrpWord d ((delta a.pc p).setWidth 21)) a =
      some { a.writeX d.index (page p) with pc := a.pc + 4 } := by
  let q := (delta a.pc p).setWidth 21
  have dec : dispatch (adrpWord d q) =
      some (.adrp (reg d) (q.extractLsb' 2 19) (q.extractLsb' 0 2) 1) := by
    simp only [adrpWord, BitVec.ofNat_or, gpr]
    simp [dispatch, ite_eq_iff, reg]
    bv_decide
  change step execute (adrpWord d q) a = _
  simp [step, dec, Fields.branch]
  simp only [execute, run, decode_adrp_aarch64_instrs_integer_arithmetic_address_pc_rel,
    execute_aarch64_instrs_integer_arithmetic_address_pc_rel, reg_nat, X_set, normal]
  have addr : page a.pc + sign_extend (q.extractLsb' 2 19 ++ q.extractLsb' 0 2 ++ 0#12) 64 = page p := by
    unfold sign_extend page
    simp only [q, delta] at *
    bv_decide
  rw [← addr]
  rfl

private theorem low (d : Reg) (a : Machine) (v : BitVec 12) :
    step execute (loWord d v) a =
      some { a.writeX d.index (a.x d.index + v.setWidth 64) with pc := a.pc + 4 } := by
  have dec : dispatch (loWord d v) = some (.add (reg d) (reg d) v 0 0 0 1) := by
    simp only [loWord, Nat.shiftLeft_eq, BitVec.ofNat_or, BitVec.ofNat_mul, gpr]
    simp [dispatch, ite_eq_iff, reg]
    bv_decide
  simp [step, dec, Fields.branch]
  simp only [execute, run, decode_add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate,
    execute_aarch64_instrs_integer_arithmetic_add_sub_immediate, reg_nat, X_read, X_set, normal]
  rw [← plus]
  rfl

private theorem relocated (d : Reg) (p : VG.Addr) (s : State) (a : Machine)
    (h : Related s a)
    (fits : ((delta a.pc p).setWidth 21).signExtend 64 = delta a.pc p) :
    ∃ b c, step execute (adrpWord d ((delta a.pc p).setWidth 21)) a = some b ∧
      After (s.write .x d (page p)) a b [] ∧
      step execute (loWord d (p.setWidth 12)) b = some c ∧
      VGEffects (s.write .x d p) a c [] (a.pc + 8) := by
  let b := { a.writeX d.index (page p) with pc := a.pc + 4 }
  have r := h.write .x d (page p)
  have first : After (s.write .x d (page p)) a b [] :=
    ⟨⟨r.gpr, r.sp, r.nzcv, r.dit, r.low, r.mem⟩, ⟨r.x18, r.vl, rfl, r.trace⟩, r.x29⟩
  have eq : b.x d.index + (p.setWidth 12).setWidth 64 = p := by
    simp [b, Machine.writeX, page]
    bv_decide
  have second := low d b (p.setWidth 12)
  rw [eq] at second
  refine ⟨_, _, adrp d a p fits, first, second, ?_⟩
  have last := h.write .x d p
  have same : (b.writeX d.index p).x = (a.writeX d.index p).x := by
    funext i
    by_cases e : i = d.index <;> simp [b, Machine.writeX, e]
  refine ⟨⟨?_, h.sp, h.nzcv, h.dit, h.low, h.mem⟩, ⟨?_, rfl, ?_, by simp [b, Machine.writeX]⟩, ?_⟩
  · exact fun i => (congrFun same _).trans (last.gpr i)
  · exact (congrFun same _).trans last.x18
  · change a.pc + 4 + 4 = a.pc + 8
    rw [BitVec.add_assoc]
    rfl
  · exact (congrFun same _).trans last.x29

theorem symbol (d : Reg) (name : String) (s t : State) (a : Machine)
    (h : Related s a) (ok : exec (.adrSym d name) s = some t)
    (fits : ((delta a.pc (s.syms name)).setWidth 21).signExtend 64 = delta a.pc (s.syms name)) :
    let p := s.syms name
    ∃ b c, step execute (adrpWord d ((delta a.pc p).setWidth 21)) a = some b ∧
      After (s.write .x d (page p)) a b [] ∧
      step execute (loWord d (p.setWidth 12)) b = some c ∧
      VGEffects t a c (addrs (.adrSym d name) s) (a.pc + 8) := by
  simp only [exec, Option.some.injEq] at ok
  subst t
  intro p
  exact relocated d p s a h fits

/-- Assume the linker resolves S+A in both unrelaxed words. The signed
page delta uses the PC of ADRP, before either instruction executes. -/
theorem adrOffset (d : Reg) (name : String) (off : Nat) (s t : Rind.AArch64.State) (a : Machine)
    (h : RindRelated s a) (ok : Rind.AArch64.exec (.adrOffset d name off) s = some t)
    (fits : let p := s.vg.syms name + BitVec.ofNat 64 off
            ((delta a.pc p).setWidth 21).signExtend 64 = delta a.pc p) :
    let p := s.vg.syms name + BitVec.ofNat 64 off
    ∃ b c, step execute (adrpWord d ((delta a.pc p).setWidth 21)) a = some b ∧
      RindRelated { s with vg := s.vg.write .x d (page p) } b ∧ Effects a b [] (a.pc + 4) ∧
      step execute (loWord d (p.setWidth 12)) b = some c ∧
      RindRelated t c ∧ Effects a c (Rind.AArch64.addrs (.adrOffset d name off) s) (a.pc + 8) := by
  simp only [Rind.AArch64.exec, Option.some.injEq] at ok
  subst t
  intro p
  obtain ⟨b, c, first, rb, second, rc⟩ := relocated d p s.vg a h.toRelated fits
  exact ⟨b, c, first, ⟨rb.toRelated, rb.x29.trans h.fp⟩, rb.toEffects, second,
    ⟨rc.toRelated, rc.x29.trans h.fp⟩, rc.toEffects⟩

theorem rindSymbol (d : Reg) (name : String) (s t : Rind.AArch64.State) (a : Machine)
    (h : RindRelated s a) (ok : Rind.AArch64.exec (.vg (.adrSym d name)) s = some t)
    (fits : ((delta a.pc (s.vg.syms name)).setWidth 21).signExtend 64 = delta a.pc (s.vg.syms name)) :
    let p := s.vg.syms name
    ∃ b c, step execute (adrpWord d ((delta a.pc p).setWidth 21)) a = some b ∧
      RindRelated { s with vg := s.vg.write .x d (page p) } b ∧ Effects a b [] (a.pc + 4) ∧
      step execute (loWord d (p.setWidth 12)) b = some c ∧
      RindRelated t c ∧ Effects a c (Rind.AArch64.addrs (.vg (.adrSym d name)) s) (a.pc + 8) := by
  simp only [Rind.AArch64.exec, Option.map_eq_some_iff] at ok
  obtain ⟨u, run, rfl⟩ := ok
  obtain ⟨b, c, first, rb, second, rc⟩ := symbol d name s.vg u a h.toRelated run fits
  exact ⟨b, c, first, ⟨rb.toRelated, rb.x29.trans h.fp⟩, rb.toEffects, second,
    ⟨rc.toRelated, rc.x29.trans h.fp⟩, rc.toEffects⟩

end ArmPilot
