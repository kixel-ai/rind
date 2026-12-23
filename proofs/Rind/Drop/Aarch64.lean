module
public import Rind.Drop.Explore
public import Rind.Aarch64.SailCall
public import RindIsa.AArch64.Zero
import VerifiedGarbage.Proof.Framework.Inline
import ArmPilot.Branch
import all ArmPilot.Scope
@[expose] public section

/-!
# Release drop glue on Arm's Sail model

A `Fun` is a function as the release ELF holds it: its words, and the
relocations a linker resolves. `step` runs one word on symbolic registers. It
reads the word with sail-arm's own decoder (`ArmPilot.dispatch`), so no other
decoder is trusted, and refuses every form it does not list. `sound` proves it
over sail-arm's `execute`.
-/

namespace Rind.Drop.AArch64
open VG ArmPilot ArmPilot.Routine

/-- A function of the release build: its name, its words and its relocations. -/
structure Fun where
  name : String
  words : List Nat
  relocs : List Rind.AArch64.Reloc := []

def Fun.object (f : Fun) : Object := ⟨some (f.words, f.relocs)⟩

/-- `f` is linked at its symbol: its plain words are as emitted, and each tail
branch encodes its callee's address, without a linker veneer. -/
structure Linked (im : Image) (f : Fun) : Prop where
  plain : ∀ i w, site f.object i = some (w, none) → im.fetch (wordPc (im.symbols f.name) i) = some (.ofNat 32 w)
  jump : ∀ i name, site f.object i = some (0x14000000, some ⟨4*i, "R_AARCH64_JUMP26", name, 0⟩) →
    ∃ off : BitVec 26, im.fetch (wordPc (im.symbols f.name) i) = some (0b000101#6 ++ off) ∧
      wordPc (im.symbols f.name) i + (off ++ 0#2).signExtend 64 = im.symbols name

/-- One step of sail-arm on the word the image holds at the PC. -/
def trans (im : Image) (a : Machine) (post : Machine → Prop) : Prop :=
  ∃ w b, im.fetch a.pc = some w ∧ ArmPilot.step execute w a = some b ∧ post b

theorem runs {im : Image} {a : Machine} {post : Machine → Prop} (h : Eventually (trans im) post a) :
    ∃ pcs z, im.Runs a pcs z ∧ post z := by
  induction h with
  | done a h => exact ⟨[], a, rfl, h⟩
  | step a _ go _ ih =>
    obtain ⟨w, b, fetch, ok, mid⟩ := go
    obtain ⟨pcs, z, run, h⟩ := ih b mid
    refine ⟨a.pc :: pcs, z, ?_, h⟩
    simp only [Image.Runs, List.length_cons, Image.run, fetch, ok, Option.bind_some]
    rw [show im.run pcs.length b = some (pcs, z) from run]
    rfl

theorem eventually {im : Image} {pcs : List Addr} : ∀ {a z : Machine} {post : Machine → Prop},
    im.Runs a pcs z → post z → Eventually (trans im) post a := by
  induction pcs with
  | nil =>
    intro a z post run h
    obtain rfl := (Prod.mk.inj (Option.some.inj run)).2
    exact .done _ h
  | cons p pcs ih =>
    intro a z post run h
    simp only [Image.Runs, List.length_cons, Image.run, Option.bind_eq_some_iff,
      Option.map_eq_some_iff] at run
    obtain ⟨w, fetch, b, ok, ⟨xs, y⟩, rest, eq⟩ := run
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj eq
    exact .step _ (· = b) ⟨w, b, fetch, ok, rfl⟩ fun _ e => e ▸ ih rest h

/-- `B` moves the PC by its field, a signed count of words. -/
theorem step_b (off : BitVec 26) (a : Machine) :
    ArmPilot.step execute (0b000101#6 ++ off) a =
      some { a with pc := a.pc + (off ++ 0#2).signExtend 64 } := by
  have lo := off.le_toInt
  have hi := off.toInt_lt
  obtain ⟨w, enc, go⟩ := ArmPilot.jump off.toInt ⟨by omega, by omega⟩
  have eq := off.toInt_eq_toNat_cond
  have lt := off.isLt
  have m : (off.toInt % 2^26).toNat = off.toNat := by split at eq <;> omega
  have word : w = 0b000101#6 ++ off := by
    rw [Rind.AArch64.jumpWord, ite_eq_left (by split at eq <;> omega), m] at enc
    refine BitVec.eq_of_toNat_eq ?_
    rw [← Option.some.inj enc, BitVec.toNat_append]
    rfl
  have bytes : BitVec.ofInt 64 (4 * off.toInt) = (off ++ 0#2).signExtend 64 := by
    refine congrArg (BitVec.ofInt 64) ?_
    have nat : (off ++ 0#2).toNat = 4 * off.toNat := by
      simp [BitVec.toNat_append, Nat.shiftLeft_eq, Nat.mul_comm]
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, nat]
    split <;> split <;> omega
  rw [← word, go, ArmPilot.target, ite_eq_left rfl, bytes]

/-- `MOVZ Wd, #imm`. -/
theorem step_movz {w : BitVec 32} {d : BitVec 5} {imm : BitVec 16} (dec : dispatch w = some (.movz d imm 0 2 0))
    (nz : d ≠ 31) (a : Machine) : ArmPilot.step execute w a =
      some { a.writeX d.toNat (imm.setWidth 64) with pc := a.pc + 4 } := by
  have h : (d.toNat == 31) = false := beq_eq_false_iff_ne.mpr fun h => nz (BitVec.eq_of_toNat_eq h)
  have run : execute (.movz d imm 0 2 0) a = some (a.writeX d.toNat (imm.setWidth 64)) := by
    simp only [execute, ArmPilot.run, decode_movk_aarch64_instrs_integer_ins_ext_insert_movewide,
      execute_aarch64_instrs_integer_ins_ext_insert_movewide, X_set, h]
    refine Eq.trans (b := some (a.writeX d.toNat
      ((0#32 &&& ~~~(0xffff#32 <<< 0) ||| imm.setWidth 32 <<< 0).setWidth 64))) rfl ?_
    simp
  exact stepped dec rfl run

private theorem reg31 {d : BitVec 5} (nz : d ≠ 31) : (d.toNat == 31) = false :=
  beq_eq_false_iff_ne.mpr fun h => nz (BitVec.eq_of_toNat_eq h)

/-- `LDRB Wt, [Xn], #imm`. -/
theorem step_ldrb {w : BitVec 32} {t n : BitVec 5} {imm : BitVec 9} (dec : dispatch w = some (.ldrbPost t n imm 1 0))
    (nt : t ≠ 31) (nn : n ≠ 31) (ne : n ≠ t) (a : Machine) : ArmPilot.step execute w a =
      some { ({ a with trace := a.trace ++ [a.x n.toNat] }.writeX t.toNat ((a.mem (a.x n.toNat)).setWidth 64)).writeX
        n.toNat (a.x n.toNat + imm.signExtend 64) with pc := a.pc + 4 } := by
  have ne : (n.toNat == t.toNat) = false := beq_eq_false_iff_ne.mpr fun h => ne (BitVec.eq_of_toNat_eq h)
  have byte : ((readLE a.mem (a.x n.toNat) 1).setWidth 32).setWidth 64 = (a.mem (a.x n.toNat)).setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    have := (a.mem (a.x n.toNat)).isLt
    simp [readLE]
  refine stepped dec rfl ?_
  rw [← byte]
  simp only [execute, ArmPilot.run, decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx,
    execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx, X_read, X_set, reg31 nt, reg31 nn, ne]
  rfl

/-- Subtracting as Arm does sets Z where the operands are equal. -/
private theorem zero_flag (x y : BitVec 32) :
    (AddWithCarry x (~~~y) 1).2.extractLsb' 2 1 = BitVec.ofBool (x == y) := by
  have sum : BitVec.ofNat 32 (x.toNat + (~~~y).toNat + (1 : BitVec 1).toNat) = x - y := by
    apply BitVec.eq_of_toNat_eq
    have := y.isLt
    simp only [BitVec.toNat_ofNat, BitVec.toNat_not, BitVec.toNat_sub, show (1 : BitVec 1).toNat = 1 from rfl]
    omega
  have bit (n z c v : BitVec 1) : (((n ++ z) ++ c) ++ v).extractLsb' 2 1 = z := by
    revert n z c v; decide
  simp only [AddWithCarry, sum]
  refine (bit _ _ _ _).trans ?_
  rw [show (x - y == 0) = (x == y) by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, BitVec.sub_eq_iff_eq_add]
    simp]
  cases x == y <;> rfl

/-- Comparing a byte as a word is comparing the byte. -/
private theorem byte_eq (x : BitVec 8) (imm : BitVec 12) (h : imm.toNat < 256) :
    ((x.setWidth 64).setWidth 32 == imm.setWidth 32) = (x == imm.setWidth 8) := by
  have := x.isLt
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← BitVec.toNat_inj, ← BitVec.toNat_inj]
  simp only [BitVec.toNat_setWidth]
  omega

/-- `CMP Wn, #imm`, of which only Z matters here. -/
theorem step_cmp {w : BitVec 32} {n : BitVec 5} {imm : BitVec 12} (dec : dispatch w = some (.subsImm 31 n imm 0 1 1 0))
    (nn : n ≠ 31) (a : Machine) : ∃ f : BitVec 4, f.extractLsb' 2 1 = BitVec.ofBool ((a.x n.toNat).setWidth 32 == imm.setWidth 32) ∧
      ArmPilot.step execute w a = some { a with nzcv := f, pc := a.pc + 4 } := by
  let f := (AddWithCarry ((a.x n.toNat).setWidth 32) (~~~(imm.setWidth 32)) 1).2
  refine ⟨f, zero_flag _ _, stepped (b := { a with nzcv := f }) dec rfl ?_⟩
  simp only [execute, ArmPilot.run, decode_add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate,
    execute_aarch64_instrs_integer_arithmetic_add_sub_immediate, X_read, reg31 nn]
  rfl

/-- `CSEL Xd, Xn, XZR, EQ`. -/
theorem step_csel {w : BitVec 32} {d n : BitVec 5} (dec : dispatch w = some (.csel d n 0 0 31 0 1))
    (nd : d ≠ 31) (nn : n ≠ 31) (a : Machine) : ArmPilot.step execute w a =
      some { a.writeX d.toNat (if a.nzcv.extractLsb' 2 1 = 1#1 then a.x n.toNat else 0) with pc := a.pc + 4 } := by
  refine stepped dec rfl ?_
  have holds : (ConditionHolds 0).run a = some (a.nzcv.extractLsb' 2 1 == 1#1, a) := rfl
  simp only [execute, ArmPilot.run, decode_csel_aarch64_instrs_integer_conditional_select,
    execute_aarch64_instrs_integer_conditional_select, X_read, X_set, reg31 nd, reg31 nn, StateT.run_bind, holds,
    Option.bind_eq_bind, Option.bind_some]
  by_cases z : a.nzcv.extractLsb' 2 1 = 1#1
  · simp only [z]
    rfl
  · simp only [beq_eq_false_iff_ne.mpr z, z]
    rfl

/-- `RET`. -/
theorem step_ret {w : BitVec 32} (dec : dispatch w = some (.ret 0 30 0 0 2 0)) (a : Machine) :
    ArmPilot.step execute w a = some { a with pc := a.x 30 } := by
  simp only [ArmPilot.step, dec]
  rfl

section Wipe
open Rind.AArch64

/-- What the AAPCS64 has a callee keep. -/
abbrev Kept := (AArch64.Reg → BitVec 64) × BitVec 64 × BitVec 64 × (AArch64.VReg → BitVec 128)

def kept (s : Rind.AArch64.State) : Kept :=
  (fun r => if r ∈ AArch64.preserved then s.vg.gpr r else 0, s.x29, s.vg.sp,
    fun r => if r ∈ AArch64.preservedV then s.vg.v r else 0)

private theorem write_kept (s : VG.AArch64.State) (x : BitVec 64) (sz : AArch64.Size) (d : AArch64.Reg) (v : BitVec sz.bits)
    (h : d ∉ AArch64.preserved) : kept ⟨s.write sz d v, x⟩ = kept ⟨s, x⟩ := by
  refine congrArg (·, _) (funext fun r => ?_)
  dsimp only [VG.AArch64.State.write]
  by_cases e : r = d
  · subst e; simp [h]
  · simp [e]

private theorem store_kept {s t : VG.AArch64.State} {x a : BitVec 64} {n : Nat} {v : BitVec (8 * n)}
    (h : s.store a n v = some t) : kept ⟨t, x⟩ = kept ⟨s, x⟩ := by
  unfold VG.AArch64.State.store at h
  split at h <;> cases h
  rfl

private theorem zero_kept {s t : Rind.AArch64.State} {l} (e : Exec isa Zero.prog s l t) : kept t = kept s := by
  refine e.keep kept (ok := fun i => (∀ s s', isa.exec i s = some s' → kept s' = kept s) ∧ ∀ s s', isa.pop i s s' = none)
    (fun h e => h.1 _ _ e) (fun h _ p _ => by rw [h.2] at p; cases p) ?_ (.inl rfl)
  intro i hi
  simp only [Zero.prog, Rind.Zero.program, Rind.Zero.Phase.prog, Rind.Zero.Phase.body, Zero.start, Zero.wide,
    Zero.word, Zero.byte, Zero.phase, instrs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
  have x0 : AArch64.Reg.x0 ∉ AArch64.preserved := by decide
  have x1 : AArch64.Reg.x1 ∉ AArch64.preserved := by decide
  have x2 : AArch64.Reg.x2 ∉ AArch64.preserved := by decide
  have flags (n : Nat) : ∀ s s', isa.exec (.cmpImm .x1 n) s = some s' → kept s' = kept s := by
    intro s s' h
    simp only [isa, Rind.AArch64.exec] at h
    split at h <;> cases h
    rfl
  have vg {i : VG.AArch64.Instr} (step : ∀ s t x, VG.AArch64.exec i s = some t → kept ⟨t, x⟩ = kept ⟨s, x⟩) :
      ∀ s s', isa.exec (.vg i) s = some s' → kept s' = kept s := by
    intro s s' h
    obtain ⟨t, h, eq⟩ := Option.map_eq_some_iff.mp (show (VG.AArch64.exec i s.vg).map (⟨·, s.x29⟩) = some s' from h)
    rw [← eq]
    exact step s.vg t s.x29 h
  have zero : ∀ s t x, VG.AArch64.exec (.vop (.movi0 .v0)) s = some t → kept ⟨t, x⟩ = kept ⟨s, x⟩ := by
    intro s t x h
    simp only [VG.AArch64.exec, AArch64.VOp.eval, Option.map_some, Option.some.injEq] at h
    subst t
    refine congrArg (fun v => ((_, _, _, v) : Kept)) (funext fun r => ?_)
    dsimp only [VG.AArch64.State.setV]
    cases r <;> rfl
  have eor : ∀ s t x, VG.AArch64.exec (.logic .eor .x .x2 .x2 .x2) s = some t → kept ⟨t, x⟩ = kept ⟨s, x⟩ := by
    intro s t x h
    cases h
    exact write_kept _ _ _ _ _ x2
  have add (n : Nat) : ∀ s t x, VG.AArch64.exec (.addImm .x .x0 .x0 n) s = some t → kept ⟨t, x⟩ = kept ⟨s, x⟩ := by
    intro s t x h
    simp only [VG.AArch64.exec] at h
    split at h <;> cases h
    exact write_kept _ _ _ _ _ x0
  have sub (n : Nat) : ∀ s t x, VG.AArch64.exec (.subImm .x .x1 .x1 n) s = some t → kept ⟨t, x⟩ = kept ⟨s, x⟩ := by
    intro s t x h
    simp only [VG.AArch64.exec] at h
    split at h <;> cases h
    exact write_kept _ _ _ _ _ x1
  have strq : ∀ s t x, VG.AArch64.exec (.strq .v0 .x0 0) s = some t → kept ⟨t, x⟩ = kept ⟨s, x⟩ := by
    intro s t x h
    simp only [VG.AArch64.exec] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact store_kept h
  have str : ∀ s t x, VG.AArch64.exec (.str .x .x2 .x0 0) s = some t → kept ⟨t, x⟩ = kept ⟨s, x⟩ := by
    intro s t x h
    simp only [VG.AArch64.exec] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact store_kept h
  have strb : ∀ s t x, VG.AArch64.exec (.strb .x2 .x0 0) s = some t → kept ⟨t, x⟩ = kept ⟨s, x⟩ := by
    intro s t x h
    simp only [VG.AArch64.exec] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact store_kept h
  simp only [or_assoc, false_or] at hi
  rcases hi with rfl | hi
  · exact ⟨vg zero, fun _ _ => rfl⟩
  rcases hi with rfl | hi
  · exact ⟨vg eor, fun _ _ => rfl⟩
  repeat' rcases hi with rfl | hi
  all_goals first
    | exact ⟨flags _, fun _ _ => rfl⟩
    | exact ⟨vg (add _), fun _ _ => rfl⟩
    | exact ⟨vg (sub _), fun _ _ => rfl⟩
    | exact ⟨vg strq, fun _ _ => rfl⟩
    | exact ⟨vg str, fun _ _ => rfl⟩
    | exact ⟨vg strb, fun _ _ => rfl⟩

/-- The machine's registers and memory as RindIsa sees them, with only the
wiped range writable. -/
private def stateOf (im : Image) (a : Machine) : Rind.AArch64.State where
  vg := { gpr := fun r => a.x r.index, sp := a.sp, nf := a.nzcv[3], zf := a.nzcv[2], c := a.nzcv[1],
          vf := a.nzcv[0], dit := a.dit, v := fun r => (a.z r.index).setWidth 128, mem := a.mem, rd := [],
          wr := [⟨a.x 0, (a.x 1).toNat⟩], syms := im.symbols }
  x29 := a.x 29

private theorem stateOf_related (im : Image) (a : Machine) : RindRelated (stateOf im a) a where
  gpr _ := rfl
  sp := rfl
  nzcv := by
    change a.nzcv = BitVec.ofBool a.nzcv[3] ++ BitVec.ofBool a.nzcv[2] ++ BitVec.ofBool a.nzcv[1] ++ BitVec.ofBool a.nzcv[0]
    generalize a.nzcv = v
    revert v; decide
  dit := rfl
  low _ := rfl
  mem := rfl
  fp := rfl

/-- What a routine returning to `a`'s link leaves as the AAPCS64 says, and the
memory it returns with. -/
structure Returned (a z : Machine) (mem : Mem) : Prop where
  pc : z.pc = a.x 30
  sp : z.sp = a.sp
  saved : ∀ r, 19 ≤ r → r ≤ 30 → z.x r = a.x r
  savedV : ∀ r, 8 ≤ r → r < 16 → (z.z r).setWidth 64 = (a.z r).setWidth 64
  mem : z.mem = mem

/-- The release `zero_bytes`, at its symbol, wipes `x1` bytes at `x0` and returns. -/
theorem zero_bytes {im : Image} {a : Machine} (load : LoadedCode im Zero.prog a.pc) :
    ∃ pcs z, im.Runs a pcs z ∧ Returned a z (Rind.Zero.wipe a.mem (a.x 0) (a.x 1).toNat) := by
  have rel := stateOf_related im a
  obtain ⟨t, l, run, mem, _⟩ := Zero.correct (stateOf im a) rfl
  have same := zero_kept run
  simp only [kept, Prod.mk.injEq] at same
  obtain ⟨gpr, fp, sp, v⟩ := same
  have gpr (r : AArch64.Reg) (h : r ∈ AArch64.preserved) : t.vg.gpr r = (stateOf im a).vg.gpr r := by
    simpa only [ite_eq_left h] using congrFun gpr r
  have link := gpr .x30 (by decide)
  obtain ⟨pcs, z, path, rz, pc⟩ :=
    sailRun (by decide +kernel) (by decide +kernel) (by decide +kernel) run link load rel rfl
  refine ⟨pcs, z, path, pc, rz.sp.trans sp, fun r lo hi => ?_, fun r lo hi => ?_, rz.mem.trans mem⟩
  · have x (q : AArch64.Reg) (h : q ∈ AArch64.preserved) (e : q.index = r) : z.x r = a.x r := by
      rw [← e]; exact (rz.gpr q).trans (gpr q h)
    have : r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27 ∨ r = 28 ∨ r = 29 ∨ r = 30 := by
      omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact x .x19 (by decide) rfl
    · exact x .x20 (by decide) rfl
    · exact x .x21 (by decide) rfl
    · exact x .x22 (by decide) rfl
    · exact x .x23 (by decide) rfl
    · exact x .x24 (by decide) rfl
    · exact x .x25 (by decide) rfl
    · exact x .x26 (by decide) rfl
    · exact x .x27 (by decide) rfl
    · exact x .x28 (by decide) rfl
    · exact rz.fp.trans fp
    · exact x .x30 (by decide) rfl
  · have y (q : AArch64.VReg) (h : q ∈ AArch64.preservedV) (e : q.index = r) :
        (z.z r).setWidth 64 = (a.z r).setWidth 64 := by
      have low := congrFun v q
      simp only [ite_eq_left h] at low
      have low := congrArg (BitVec.setWidth 64) ((rz.low q).trans low)
      rw [e] at low
      simpa only [stateOf, e, BitVec.setWidth_setWidth_of_le _ (show 64 ≤ 128 by decide)] using low
    have : r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact y .v8 (by decide) rfl
    · exact y .v9 (by decide) rfl
    · exact y .v10 (by decide) rfl
    · exact y .v11 (by decide) rfl
    · exact y .v12 (by decide) rfl
    · exact y .v13 (by decide) rfl
    · exact y .v14 (by decide) rfl
    · exact y .v15 (by decide) rfl
end Wipe

/-- What a register holds, in terms of the registers and memory on entry: the
last two are the value's byte at `off` and that byte's address. -/
inductive Val where
  | init (r : Nat)
  | const (n : BitVec 64)
  | byte (off : Nat)
  | field (off : Nat)
  deriving DecidableEq

def Val.eval (a : Machine) : Val → BitVec 64
  | .init r => a.x r
  | .const n => n
  | .byte off => (a.mem (a.x 0 + BitVec.ofNat 64 off)).setWidth 64
  | .field off => a.x 0 + BitVec.ofNat 64 off

/-- What a function whose `x0` holds this returns. -/
def Val.ret : Val → Ret
  | .const n => if n = 0 then .null else .any
  | .field off => .field off
  | _ => .any

theorem Val.ret_eval (a : Machine) : ∀ v : Val, v.ret.Holds (a.x 0) (v.eval a)
  | .const n => by
    change (if n = 0 then Ret.null else Ret.any).Holds _ n
    split
    · assumption
    · trivial
  | .field _ => rfl
  | .init _ | .byte _ => trivial

/-- A point in a function, the registers written since entry, latest first,
the byte of the value that Z compares and with what, and what the path found
of the value. -/
structure Sym where
  fn : Fun
  at' : Nat := 0
  regs : List (Nat × Val) := []
  flags : Option (Nat × BitVec 8) := none
  facts : List Fact := []

def Sym.reg (s : Sym) (r : Nat) : Val := (s.regs.lookup r).getD (.init r)

/-- `x19`-`x30`, the link included, hold what they did on entry. -/
def Sym.keeps (s : Sym) : Bool := (List.range' 19 12).all fun r => s.reg r = .init r

/-- The release build's name for the wipe, whose program `Zero.correct` is about. -/
def zeroName : String := "rind::low::aarch64::cpu::zero_bytes"

/-- One word on symbolic registers. A branch to the wipe ends the path, as
`ret` does: the wipe returns to the entry's own caller. -/
def step (code : List Fun) (s : Sym) : Option (Next Sym) :=
  match site s.fn.object s.at' with
  | some (w, none) =>
    match dispatch (.ofNat 32 w) with
    | some (.movz d imm 0 2 0) =>
      if d = 31 then none
      else some (.go [{ s with at' := s.at' + 1, regs := (d.toNat, .const (imm.setWidth 64)) :: s.regs }])
    -- ldrb wt, [xn], #imm
    | some (.ldrbPost t n imm 1 0) =>
      if t = 31 ∨ n = 31 ∨ n = t ∨ imm.msb = true ∨ s.reg n.toNat ≠ .init 0 then none
      else some (.go [{ s with
        at' := s.at' + 1, regs := (n.toNat, .field imm.toNat) :: (t.toNat, .byte 0) :: s.regs }])
    -- cmp wn, #imm
    | some (.subsImm 31 n imm 0 1 1 0) =>
      match s.reg n.toNat with
      | .byte off =>
        if n = 31 ∨ 256 ≤ imm.toNat then none
        else some (.go [{ s with at' := s.at' + 1, flags := some (off, imm.setWidth 8) }])
      | _ => none
    -- csel xd, xn, xzr, eq
    | some (.csel d n 0 0 31 0 1) =>
      match s.flags with
      | some (off, k) =>
        let after (z : Bool) : Sym := { s with
          at' := s.at' + 1, regs := (d.toNat, if z then s.reg n.toNat else .const 0) :: s.regs
          facts := ⟨off, k, z⟩ :: s.facts }
        if d = 31 ∨ n = 31 then none else some (.go [after true, after false])
      | none => none
    | some (.ret 0 30 0 0 2 0) => if s.keeps then some (.done ⟨s.facts, [], (s.reg 0).ret⟩) else none
    | _ => none
  | some (w, some r) =>
    if w = 0x14000000 ∧ r = ⟨4 * s.at', "R_AARCH64_JUMP26", r.sym, 0⟩ then
      if r.sym = zeroName then
        match s.reg 0, s.reg 1 with
        | .init 0, .const n => if s.keeps then some (.done ⟨s.facts, [.wipe [] 0 (.const n.toNat)], .any⟩) else none
        | _, _ => none
      else (code.find? (·.name == r.sym)).map fun f => .go [{ s with fn := f, at' := 0 }]
    else none
  | none => none

/-- Every function of `code`, and the wipe, linked in the image. -/
structure Loaded (im : Image) (code : List Fun) : Prop where
  funs : ∀ f ∈ code, Linked im f
  zero : LoadedCode im Rind.AArch64.Zero.prog (im.symbols zeroName)

/-- The machine `b` is at the point `s`, having run from `a`. -/
structure Describes (im : Image) (code : List Fun) (a : Machine) (s : Sym) (b : Machine) : Prop where
  fn : s.fn ∈ code
  pc : b.pc = wordPc (im.symbols s.fn.name) s.at'
  x : ∀ r, b.x r = (s.reg r).eval a
  sp : b.sp = a.sp
  z : b.z = a.z
  mem : b.mem = a.mem
  flags : ∀ off k, s.flags = some (off, k) →
    b.nzcv.extractLsb' 2 1 = BitVec.ofBool (a.mem (a.x 0 + BitVec.ofNat 64 off) == k)
  facts : ∀ f ∈ s.facts, f.on (a.mem (a.x 0 + BitVec.ofNat 64 f.off)) = true

/-- A path's effects are all it did to memory: it returned as the path says,
and what it found of the value holds. -/
structure Ends (a : Machine) (e : End) (b : Machine) : Prop where
  returned : Returned a b (run (fun _ _ => 0) (a.x 0) a.mem e.effects)
  facts : ∀ f ∈ e.facts, f.on (a.mem (a.x 0 + BitVec.ofNat 64 f.off)) = true
  ret : e.ret.Holds (a.x 0) (b.x 0)

/-- Writing a register. -/
theorem Sym.writeX {s : Sym} {a b : Machine} (x : ∀ r, b.x r = (s.reg r).eval a) (d : Nat) {v : Val} {n : BitVec 64}
    (h : n = v.eval a) (q : Nat) : (b.writeX d n).x q = (({ s with regs := (d, v) :: s.regs } : Sym).reg q).eval a := by
  simp only [Machine.writeX, Sym.reg, List.lookup]
  by_cases e : q = d
  · subst e; simp [h]
  · simp only [e, ↓reduceIte, beq_eq_false_iff_ne.mpr e]; exact x q

theorem Describes.keeps {im : Image} {code : List Fun} {a b : Machine} {s : Sym} (r : Describes im code a s b)
    (keeps : s.keeps = true) (q : Nat) (lo : 19 ≤ q) (hi : q ≤ 30) : b.x q = a.x q := by
  rw [r.x, show s.reg q = .init q from
    of_decide_eq_true (List.all_eq_true.mp keeps q (List.mem_range'_1.mpr ⟨lo, by omega⟩))]
  rfl

theorem sound {im : Image} {code : List Fun} (load : Loaded im code) (a : Machine) :
    Sound (trans im) (step code) (Describes im code a) (Ends a) := by
  intro s b r
  have link := load.funs _ r.fn
  constructor
  · intro ss e
    unfold step at e
    split at e
    · next w here =>
      have fetch : im.fetch b.pc = some (.ofNat 32 w) := by rw [r.pc]; exact link.plain _ _ here
      have next : b.pc + 4 = wordPc (im.symbols s.fn.name) (s.at' + 1) := by rw [r.pc]; rfl
      split at e <;> try contradiction
      · -- movz
        next d imm dec =>
        split at e <;> cases e
        next nz =>
        refine .step _ _ ⟨_, _, fetch, step_movz dec nz b, rfl⟩ ?_
        rintro _ rfl
        exact .done _ ⟨_, .head _, { r with pc := next, x := Sym.writeX r.x _ rfl }⟩
      · -- ldrb
        next t n imm dec =>
        split at e <;> cases e
        next ok =>
        simp only [not_or, ne_eq, Decidable.not_not, Bool.not_eq_true] at ok
        obtain ⟨nt, nn, ne, pos, self⟩ := ok
        refine .step _ _ ⟨_, _, fetch, step_ldrb dec nt nn ne b, rfl⟩ ?_
        rintro _ rfl
        have ptr : b.x n.toNat = a.x 0 := by rw [r.x, self]; rfl
        have off : imm.signExtend 64 = BitVec.ofNat 64 imm.toNat := by
          rw [BitVec.signExtend_eq_setWidth_of_msb_false pos]; exact BitVec.eq_of_toNat_eq (by simp)
        refine .done _ ⟨_, .head _, { r with pc := next, x := ?_ }⟩
        refine Sym.writeX (Sym.writeX (b := { b with trace := _ }) r.x t.toNat (v := .byte 0) ?_) n.toNat ?_
        · simp only [Val.eval, ptr, r.mem, BitVec.add_zero]
        · simp only [Val.eval, ptr, off]
      · -- cmp
        next n imm dec =>
        split at e <;> try contradiction
        next off held =>
        split at e <;> cases e
        next ok =>
        rw [not_or, Nat.not_le] at ok
        obtain ⟨f, z, go⟩ := step_cmp dec ok.1 b
        refine .step _ _ ⟨_, _, fetch, go, rfl⟩ ?_
        rintro _ rfl
        refine .done _ ⟨_, .head _, { r with pc := next, flags := ?_ }⟩
        rintro _ _ ⟨⟩
        rw [z, r.x, held]
        exact congrArg BitVec.ofBool (byte_eq _ _ ok.2)
      · -- csel
        next d n dec =>
        split at e <;> try contradiction
        next off k flags =>
        split at e <;> cases e
        next ok =>
        rw [not_or] at ok
        refine .step _ _ ⟨_, _, fetch, step_csel dec ok.1 ok.2 b, rfl⟩ ?_
        rintro _ rfl
        rw [r.flags _ _ flags]
        have fact (z : Bool) (h : (a.mem (a.x 0 + BitVec.ofNat 64 off) == k) = z) :
            ∀ f ∈ (⟨off, k, z⟩ : Fact) :: s.facts, f.on (a.mem (a.x 0 + BitVec.ofNat 64 f.off)) = true := by
          intro f hf
          rcases List.mem_cons.mp hf with rfl | hf
          · simp [Fact.on, h]
          · exact r.facts f hf
        cases z : a.mem (a.x 0 + BitVec.ofNat 64 off) == k
        · exact .done _ ⟨_, .tail _ (.head _), { r with pc := next, x := Sym.writeX r.x _ rfl, facts := fact _ z }⟩
        · exact .done _ ⟨_, .head _, { r with pc := next, x := Sym.writeX r.x _ (r.x _), facts := fact _ z }⟩
      · -- ret
        split at e <;> cases e
    · next w rel here =>
      split at e <;> try contradiction
      next h =>
      obtain ⟨rfl, eq⟩ := h
      split at e
      · split at e
        · split at e <;> cases e
        · contradiction
      obtain ⟨f, found, e⟩ := Option.map_eq_some_iff.mp e
      cases e
      have name : f.name = rel.sym := by simpa using List.find?_some found
      obtain ⟨off, fetch, dest⟩ := link.jump _ _ (eq ▸ here)
      refine .step _ _ ⟨_, _, by rw [r.pc]; exact fetch, step_b off b, rfl⟩ ?_
      rintro _ rfl
      refine .done _ ⟨_, .head _, { r with fn := List.mem_of_find?_eq_some found, pc := ?_, x := r.x }⟩
      change b.pc + _ = im.symbols f.name
      rw [r.pc, dest, name]
    · contradiction
  · intro es e
    unfold step at e
    split at e
    · next w here =>
      split at e <;> try contradiction
      · split at e <;> cases e
      · split at e <;> cases e
      · split at e <;> try contradiction
        split at e <;> cases e
      · split at e <;> try contradiction
        split at e <;> cases e
      · next dec =>
        split at e <;> cases e
        next keeps =>
        refine .step _ _ ⟨_, _, by rw [r.pc]; exact link.plain _ _ here, step_ret dec b, rfl⟩ ?_
        rintro _ rfl
        have keeps := r.keeps keeps
        refine .done _ ⟨⟨keeps 30 (by decide) (by decide), r.sp, keeps, fun _ _ _ => by rw [r.z], r.mem⟩, r.facts, ?_⟩
        change (s.reg 0).ret.Holds _ (b.x 0)
        rw [r.x]
        exact Val.ret_eval a _
    · next w rel here =>
      split at e <;> try contradiction
      next h =>
      obtain ⟨rfl, eq⟩ := h
      split at e
      · next name =>
        split at e <;> try contradiction
        next n self len =>
        split at e <;> cases e
        next keeps =>
        have keeps := r.keeps keeps
        obtain ⟨off, fetch, dest⟩ := link.jump _ _ (eq ▸ here)
        refine .step _ _ ⟨_, _, by rw [r.pc]; exact fetch, step_b off b, rfl⟩ ?_
        rintro _ rfl
        have pc : b.pc + (off ++ 0#2).signExtend 64 = im.symbols zeroName := by rw [r.pc, dest, name]
        obtain ⟨pcs, z, run, ret⟩ := zero_bytes (im := im)
          (a := { b with pc := b.pc + (off ++ 0#2).signExtend 64 }) (by simpa only [pc] using load.zero)
        refine eventually run ⟨⟨ret.pc.trans (keeps 30 (by decide) (by decide)), ret.sp.trans r.sp,
          fun q lo hi => (ret.saved q lo hi).trans (keeps q lo hi),
          fun q lo hi => (ret.savedV q lo hi).trans (by rw [r.z]), ret.mem.trans ?_⟩, r.facts, trivial⟩
        have ptr : b.x 0 = a.x 0 := by rw [r.x, self]; rfl
        have size : b.x 1 = n := by rw [r.x, len]; rfl
        change Rind.Zero.wipe b.mem (b.x 0) (b.x 1).toNat = _
        rw [ptr, size, r.mem, run_whole]
      · obtain ⟨f, _, e⟩ := Option.map_eq_some_iff.mp e
        cases e
    · contradiction

/-- A function's entry is where its first path starts. -/
theorem Describes.start {im : Image} {code : List Fun} {f : Fun} (hf : f ∈ code) {a : Machine}
    (pc : a.pc = im.symbols f.name) : Describes im code a { fn := f } a where
  fn := hf
  pc := pc
  x _ := rfl
  sp := rfl
  z := rfl
  mem := rfl
  flags := nofun
  facts := nofun

/-- From its entry in a loaded image, a function whose paths are its
certificate's returns to its caller with its whole value wiped, the rest of
memory unchanged, and the registers and stack its caller expects. -/
theorem wipes {im : Image} {code : List Fun} (load : Loaded im code) {f : Fun} (hf : f ∈ code)
    {fuel : Nat} {g : Glue} (cert : g.ok) (whole : g.wipes = .whole)
    (found : paths (step code) fuel { fn := f } = some g.paths) {a : Machine}
    (pc : a.pc = im.symbols f.name) :
    ∃ pcs z, im.Runs a pcs z ∧ Returned a z (Rind.Zero.wipe a.mem (a.x 0) g.size) := by
  obtain ⟨pcs, z, path, e, mem, ret, _⟩ := runs ((sound load a).wipes found (.start hf pc))
  refine ⟨pcs, z, path, ret.pc, ret.sp, ret.saved, ret.savedV, ret.mem.trans ?_⟩
  rw [correct g cert (by rw [whole]; decide) _ mem, Glue.span, whole]

/-- From its entry in a loaded image, an accessor whose paths find the variant
`v` returns to its caller with the address of `v`'s payload if the value is of
that variant, or null if not, and all memory unchanged. -/
theorem finds_at {im : Image} {code : List Fun} (load : Loaded im code) {f : Fun} (hf : f ∈ code)
    {fuel : Nat} {e : Enum} {v : Variant} (found : (explore (step code) fuel { fn := f }).any (v.found e) = true)
    {a : Machine} (pc : a.pc = im.symbols f.name) :
    ∃ pcs z, im.Runs a pcs z ∧ Returned a z a.mem ∧ z.x 0 = v.payload e a.mem (a.x 0) := by
  obtain ⟨pcs, z, path, all, ok, d, mem, ends⟩ := runs ((sound load a).finds found (.start hf pc))
  obtain ⟨none, is⟩ := Variant.found_payload ok mem ends.facts ends.ret
  have ret := ends.returned
  rw [none] at ret
  exact ⟨pcs, z, path, ret, is⟩

end Rind.Drop.AArch64
