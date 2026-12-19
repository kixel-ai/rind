module
public import Rind.X86_64.Sha2Loop
import VerifiedGarbage.Proof.Framework.AddrArith
@[expose] public section

/-! # The aligned stack allocation and the register save area -/

open VG VG.X86_64 Rind.X86_64.Sha2 rind.x86_64.asm

namespace rind.x86_64.sha2asm

def unaligned (p : Path) (sp : Addr) :=
  sp - 48 - (BitVec.ofNat 32 (16*p.bytes+32)).signExtend 64

def bottom (p : Path) (sp : Addr) := unaligned p sp &&& (-64 : BitVec 32).signExtend 64

def scratch (sp fp : Addr) : Region := ⟨fp, sp.toNat - fp.toNat⟩
def claimed (sp fp : Addr) : Region := ⟨fp, 8 + (sp.toNat - fp.toNat)⟩

/-- From the aligned ring to the old SP, including the 32 bytes of arguments
and the six pushed registers. -/
structure Space (p : Path) (lo sp fp : Addr) : Prop where
  low : lo.toNat ≤ fp.toNat
  size : fp.toNat + 16*p.bytes + 80 ≤ sp.toNat
  top : sp.toNat + 8 ≤ 2^64
  align : fp.toNat % 16 = 0

theorem round_down (x : Addr) :
    let y := x &&& (-64 : BitVec 32).signExtend 64
    y.toNat ≤ x.toNat ∧ x.toNat ≤ y.toNat + 63 ∧ y.toNat % 16 = 0 := by
  have eq : x &&& (-64 : BitVec 32).signExtend 64 = x >>> 6 <<< 6 := by
    rw [BitVec.shiftLeft_ushiftRight]; rfl
  simp only [eq, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  omega

theorem space_of (p : Path) (lo sp : Addr) (hl : lo.toNat + 16*p.bytes+143 ≤ sp.toNat)
    (ht : sp.toNat + 8 ≤ 2^64) : Space p lo sp (bottom p sp) := by
  have e : (unaligned p sp).toNat + 16*p.bytes+80 = sp.toNat := by
    have ext : (BitVec.ofNat 32 (16*p.bytes+32)).signExtend 64 = BitVec.ofNat 64 (16*p.bytes+32) := by
      cases p <;> decide
    have small : 16*p.bytes+32 < 2^64 := by cases p <;> decide
    rw [unaligned, ext, BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat,
      show (48 : Addr).toNat = 48 by rfl]
    omega
  obtain ⟨le, diff, align⟩ := round_down (unaligned p sp)
  unfold bottom
  exact ⟨by omega, by omega, ht, align⟩

def saved (mem : Mem) (sp : Addr) (g : Reg → Addr) : Mem :=
  (((((mem.writeW (sp-8) (g .rbx)).writeW (sp-16) (g .rbp)).writeW (sp-24) (g .r12)).writeW
    (sp-32) (g .r13)).writeW (sp-40) (g .r14)).writeW (sp-48) (g .r15)

private def grow (g : State) (v : Addr) (n : Nat) (rest : List Region) : State :=
  { g.setReg .rsp v with wr := ⟨v, n⟩ :: rest }

private theorem down (s : S) (v : Addr) {n : Nat} {rest : List Region}
    (hw : s.vg.wr = ⟨s.vg.gpr .rsp, n⟩ :: rest)
    (h : s.lo.toNat ≤ v.toNat ∧ v.toNat ≤ (s.vg.gpr .rsp).toNat) :
    Rind.X86_64.moveSp s v =
      some {s with vg := grow s.vg v (n + ((s.vg.gpr .rsp).toNat - v.toNat)) rest} := by
  simp only [Rind.X86_64.moveSp, Rind.X86_64.claimed, hw, ↓reduceIte, Option.bind_some, h,
    List.tail_cons, grow, and_self]

private theorem push (s : S) (r : Reg) {n : Nat} {rest : List Region}
    (hr : r ≠ .rsp) (hw : s.vg.wr = ⟨s.vg.gpr .rsp, n⟩ :: rest)
    (hl : s.lo.toNat + 8 ≤ (s.vg.gpr .rsp).toNat) :
    Rind.X86_64.exec (.push r) s = some
      {s with vg := setMem (grow s.vg (s.vg.gpr .rsp - 8) (n+8) rest) (s.vg.mem.writeW (s.vg.gpr .rsp - 8) (s.vg.gpr r))} := by
  have e : (s.vg.gpr .rsp - 8).toNat + 8 = (s.vg.gpr .rsp).toNat := by
    bv_omega
  rw [Rind.X86_64.exec, ite_eq_right hr, down s _ hw ⟨by omega, by omega⟩,
    show (s.vg.gpr .rsp).toNat - (s.vg.gpr .rsp - 8).toNat = 8 by omega, Option.bind_some]
  rw [store64_of, Option.map_some]
  · rfl
  · apply inR List.mem_cons_self
    simp [grow]

private theorem grow_reg (g : State) (v : Addr) (n : Nat) (rest : List Region) (r : Reg) :
    (grow g v n rest).gpr r = if r = .rsp then v else g.gpr r := rfl
private theorem grow_wr (g : State) (v : Addr) (n : Nat) (rest : List Region) :
    (grow g v n rest).wr = ⟨v, n⟩ :: rest := rfl
private theorem grow_mem (g : State) (v : Addr) (n : Nat) (rest : List Region) :
    (grow g v n rest).mem = g.mem := rfl

def pushes := (prologue .scalar256).take 7

structure Pushed (s u : S) (rest : List Region) : Prop where
  sp : u.vg.gpr .rsp = s.vg.gpr .rsp - 48
  ax : u.vg.gpr .rax = s.vg.gpr .rsp
  di : u.vg.gpr .rdi = s.vg.gpr .rdi
  si : u.vg.gpr .rsi = s.vg.gpr .rsi
  dx : u.vg.gpr .rdx = s.vg.gpr .rdx
  mem : u.vg.mem = saved s.vg.mem (s.vg.gpr .rsp) s.vg.gpr
  wr : u.vg.wr = ⟨s.vg.gpr .rsp - 48, 56⟩ :: rest
  rd : u.vg.rd = s.vg.rd
  sym : u.vg.syms = s.vg.syms
  lo : u.lo = s.lo

set_option linter.unusedSimpArgs false

theorem pushes_run {s : S} {rest : List Region} (hw : s.vg.wr = ⟨s.vg.gpr .rsp, 8⟩ :: rest)
    (hl : s.lo.toNat + 48 ≤ (s.vg.gpr .rsp).toNat) :
    ∃ u, Runs pushes s u ∧ Pushed s u rest := by
  apply runs_of_eq
  · rw [execBlock_acc]
    rw [show pushes = [.vg (.mov .rax (.reg .rsp)), .push .rbx, .push .rbp, .push .r12, .push .r13,
      .push .r14, .push .r15] from rfl, execAcc_cons, Rind.X86_64.exec, VG.X86_64.exec]
    simp only [readSrc, Option.map_some, Option.bind_some]
    rw [execAcc_cons, push (rest := rest) (n := 8), execAcc_cons, push (rest := rest) (n := 16),
      execAcc_cons, push (rest := rest) (n := 24), execAcc_cons, push (rest := rest) (n := 32),
      execAcc_cons, push (rest := rest) (n := 40), execAcc_cons, push (rest := rest) (n := 48)]
    · rfl
    all_goals
      simp -implicitDefEqProofs only [gpr_setMem, wr_setMem, grow_reg, grow_wr, gpr_setReg,
        wr_setReg, hw, reduceCtorEq, ↓reduceIte, Nat.reduceAdd, BitVec.sub_sub, ne_eq, not_false_eq_true]
    all_goals bv_omega
  · constructor <;> first | rfl |
      (simp -implicitDefEqProofs only [gpr_setMem, mem_setMem, wr_setMem, grow_reg, grow_mem, grow_wr,
        gpr_setReg, mem_setReg, reduceCtorEq, ↓reduceIte, saved, BitVec.sub_sub]; rfl)

def limit (p : Path) (s : S) := s.vg.gpr .rsi + (s.vg.gpr .rdx <<< 4) * BitVec.ofNat 64 p.bytes

def reserve (p : Path) := ((prologue p).drop 7).take 4

structure Reserved (p : Path) (s u : S) (rest : List Region) : Prop where
  sp : u.vg.gpr .rsp = bottom p (s.vg.gpr .rsp)
  ax : u.vg.gpr .rax = s.vg.gpr .rsp
  di : u.vg.gpr .rdi = s.vg.gpr .rdi
  si : u.vg.gpr .rsi = s.vg.gpr .rsi
  dx : u.vg.gpr .rdx = limit p s
  mem : u.vg.mem = saved s.vg.mem (s.vg.gpr .rsp) s.vg.gpr
  wr : u.vg.wr = claimed (s.vg.gpr .rsp) (bottom p (s.vg.gpr .rsp)) :: rest
  rd : u.vg.rd = s.vg.rd
  sym : u.vg.syms = s.vg.syms
  lo : u.lo = s.lo

private theorem grow_rd (g : State) (v : Addr) (n : Nat) (rest : List Region) :
    (grow g v n rest).rd = g.rd := rfl
private theorem grow_sym (g : State) (v : Addr) (n : Nat) (rest : List Region) :
    (grow g v n rest).syms = g.syms := rfl

local macro "reserve_simp" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp -implicitDefEqProofs only [$xs,*, reserve, prologue, List.cons_append, List.drop_succ_cons,
    List.drop_zero, List.take_succ_cons, List.take_zero, execAcc_cons, execAcc_nil,
    Rind.X86_64.exec, VG.X86_64.exec, execShift, execAlu, readSrc, Option.bind_some, Option.map_some,
    State.ea, gpr_setReg, gpr_setFlags, gpr_arithFlags, mem_setReg, mem_setFlags, wr_setReg, wr_setFlags,
    rd_setReg, rd_setFlags, syms_reg, syms_flags, grow_reg, grow_wr, grow_mem, grow_rd, grow_sym,
    reduceCtorEq, and_self, or_true, true_or, ↓reduceIte, show (1 ≤ 4 ∧ 4 ≤ 63) from by decide,
    show BitVec.ofInt 64 0 = 0 from rfl, add_zero'])

theorem reserve_run {p : Path} {s u : S} {rest : List Region} (h : Pushed s u rest)
    (hs : Space p s.lo (s.vg.gpr .rsp) (bottom p (s.vg.gpr .rsp))) :
    ∃ v, Runs (reserve p) u v ∧ Reserved p s v rest := by
  have lo := hs.low
  have sz := hs.size
  have le := (round_down (unaligned p (s.vg.gpr .rsp))).1
  change (bottom p (s.vg.gpr .rsp)).toNat ≤ _ at le
  have sub : (unaligned p (s.vg.gpr .rsp)).toNat ≤ (s.vg.gpr .rsp - 48).toNat := by
    have ext : (BitVec.ofNat 32 (16*p.bytes+32)).signExtend 64 = BitVec.ofNat 64 (16*p.bytes+32) := by
      cases p <;> decide
    rw [unaligned, ext, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_sub,
      show (48 : Addr).toNat = 48 from rfl]
    omega
  let n := 56 + ((s.vg.gpr .rsp - 48).toNat - (unaligned p (s.vg.gpr .rsp)).toNat)
  apply runs_of_eq
  · rw [execBlock_acc]
    reserve_simp [h.sp]
    rw [down (n := 56) (rest := rest)]
    · reserve_simp [h.sp]
      rw [down (n := n) (rest := rest)]
      · rfl
      · reserve_simp [h.sp]; rfl
      · reserve_simp [h.sp, h.lo]; exact ⟨lo, le⟩
    · reserve_simp [h.sp, h.wr]
    · reserve_simp [h.sp, h.lo]; exact ⟨lo.trans le, sub⟩
  · constructor <;> reserve_simp [h.sp, h.ax, h.di, h.si, h.dx, h.mem, h.rd, h.sym, h.lo,
      limit, bottom, unaligned, claimed, n]
    simp only [List.cons.injEq, Region.mk.injEq, true_and, and_true]
    change 56 + ((s.vg.gpr .rsp - 48).toNat - (unaligned p (s.vg.gpr .rsp)).toNat) +
      ((unaligned p (s.vg.gpr .rsp)).toNat - (bottom p (s.vg.gpr .rsp)).toNat) = _
    have e : (s.vg.gpr .rsp - 48).toNat + 48 = (s.vg.gpr .rsp).toNat := by bv_omega
    unfold bottom unaligned at *
    omega

end rind.x86_64.sha2asm
