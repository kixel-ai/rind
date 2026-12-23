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

/-- What a register holds, in terms of the registers on entry. -/
inductive Val where
  | init (r : Nat)
  | const (n : BitVec 64)
  deriving DecidableEq

def Val.eval (a : Machine) : Val → BitVec 64
  | .init r => a.x r
  | .const n => n

/-- A point in a function, and the registers written since entry, latest first. -/
structure Sym where
  fn : Fun
  at' : Nat := 0
  regs : List (Nat × Val) := []

def Sym.reg (s : Sym) (r : Nat) : Val := (s.regs.lookup r).getD (.init r)

/-- `x19`-`x30`, the link included, hold what they did on entry. -/
def Sym.keeps (s : Sym) : Bool := (List.range' 19 12).all fun r => s.reg r = .init r

/-- The release build's name for the wipe, whose program `Zero.correct` is about. -/
def zeroName : String := "rind::low::aarch64::cpu::zero_bytes"

/-- One word on symbolic registers. A branch to the wipe ends the path, as the
wipe returns to the entry's own caller. -/
def step (code : List Fun) (s : Sym) : Option (Next Sym) :=
  match site s.fn.object s.at' with
  | some (w, none) =>
    match dispatch (.ofNat 32 w) with
    | some (.movz d imm 0 2 0) =>
      if d = 31 then none
      else some (.go [{ s with at' := s.at' + 1, regs := (d.toNat, .const (imm.setWidth 64)) :: s.regs }])
    | _ => none
  | some (w, some r) =>
    if w = 0x14000000 ∧ r = ⟨4 * s.at', "R_AARCH64_JUMP26", r.sym, 0⟩ then
      if r.sym = zeroName then
        match s.reg 0, s.reg 1 with
        | .init 0, .const n => if s.keeps then some (.done [.wipe [] 0 (.const n.toNat)]) else none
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

theorem sound {im : Image} {code : List Fun} (load : Loaded im code) (a : Machine) :
    Sound (trans im) (step code) (Describes im code a)
      (fun es b => Returned a b (run (fun _ _ => 0) (a.x 0) a.mem es)) := by
  intro s b r
  have link := load.funs _ r.fn
  constructor
  · intro ss e
    unfold step at e
    split at e
    · next w here =>
      split at e <;> try contradiction
      next d imm dec =>
      split at e <;> cases e
      next nz =>
      refine .step _ _ ⟨_, _, by rw [r.pc]; exact link.plain _ _ here, step_movz dec nz b, rfl⟩ ?_
      rintro _ rfl
      refine .done _ ⟨_, .head _, r.fn, by rw [r.pc]; rfl, fun q => ?_, r.sp, r.z, r.mem⟩
      simp only [Machine.writeX, Sym.reg, List.lookup]
      by_cases h : q = d.toNat
      · subst h; simp [Val.eval]
      · simp only [h, ↓reduceIte, beq_eq_false_iff_ne.mpr h]; exact r.x q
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
      refine .done _ ⟨_, .head _, List.mem_of_find?_eq_some found, ?_, r.x, r.sp, r.z, r.mem⟩
      change b.pc + _ = im.symbols f.name
      rw [r.pc, dest, name]
    · contradiction
  · intro es e
    unfold step at e
    split at e
    · split at e <;> try contradiction
      split at e <;> cases e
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
        have keeps (q : Nat) (lo : 19 ≤ q) (hi : q ≤ 30) : b.x q = a.x q := by
          rw [r.x, show s.reg q = .init q from
            of_decide_eq_true (List.all_eq_true.mp keeps q (List.mem_range'_1.mpr ⟨lo, by omega⟩))]
          rfl
        obtain ⟨off, fetch, dest⟩ := link.jump _ _ (eq ▸ here)
        refine .step _ _ ⟨_, _, by rw [r.pc]; exact fetch, step_b off b, rfl⟩ ?_
        rintro _ rfl
        have pc : b.pc + (off ++ 0#2).signExtend 64 = im.symbols zeroName := by rw [r.pc, dest, name]
        obtain ⟨pcs, z, run, ret⟩ := zero_bytes (im := im)
          (a := { b with pc := b.pc + (off ++ 0#2).signExtend 64 }) (by simpa only [pc] using load.zero)
        refine eventually run ⟨ret.pc.trans (keeps 30 (by decide) (by decide)), ret.sp.trans r.sp,
          fun q lo hi => (ret.saved q lo hi).trans (keeps q lo hi),
          fun q lo hi => (ret.savedV q lo hi).trans (by rw [r.z]), ret.mem.trans ?_⟩
        have ptr : b.x 0 = a.x 0 := by rw [r.x, self]; rfl
        have size : b.x 1 = n := by rw [r.x, len]; rfl
        change Rind.Zero.wipe b.mem (b.x 0) (b.x 1).toNat = _
        rw [ptr, size, r.mem, run_whole]
      · obtain ⟨f, _, e⟩ := Option.map_eq_some_iff.mp e
        cases e
    · contradiction

/-- From its entry in a loaded image, a function whose paths are its
certificate's returns to its caller with its whole value wiped, the rest of
memory unchanged, and the registers and stack its caller expects. -/
theorem wipes {im : Image} {code : List Fun} (load : Loaded im code) {f : Fun} (hf : f ∈ code)
    {fuel : Nat} {g : Glue} (cert : g.ok) (whole : g.wipes = .whole)
    (found : paths (step code) fuel ⟨f, 0, []⟩ = some g.paths) {a : Machine}
    (pc : a.pc = im.symbols f.name) :
    ∃ pcs z, im.Runs a pcs z ∧ Returned a z (Rind.Zero.wipe a.mem (a.x 0) g.size) := by
  obtain ⟨pcs, z, path, es, mem, ret⟩ := runs ((sound load a).wipes found
    (r := ⟨hf, pc, fun _ => rfl, rfl, rfl, rfl⟩))
  refine ⟨pcs, z, path, ret.pc, ret.sp, ret.saved, ret.savedV, ret.mem.trans ?_⟩
  rw [correct g cert (by rw [whole]; decide) es mem, Glue.span, whole]

end Rind.Drop.AArch64
