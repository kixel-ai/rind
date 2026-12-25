module
public import Trial.Checks
@[expose] public section

/-! `Related` by the registers' values, where a write changes one of them. -/

namespace Trial
open Armv9 Register
set_option autoImplicit true

/-- x0-x30 by number, as Arm's `read_gpr` and `write_gpr` name them. -/
def gprs : List Register := [.R0, .R1, .R2, .R3, .R4, .R5, .R6, .R7, .R8, .R9, .R10, .R11, .R12, .R13, .R14, .R15,
  .R16, .R17, .R18, .R19, .R20, .R21, .R22, .R23, .R24, .R25, .R26, .R27, .R28, .R29, .R30]
def gpr (i : Nat) : Register := gprs.getD i .R30
theorem gprType (i : Nat) : RegisterType (gpr i) = BitVec 64 := by
  iterate 31 (rcases i with _ | i; · rfl)
  rfl
theorem gpr_ne {q : Register} (h : q ∉ gprs) (i : Nat) : gpr i ≠ q := by
  rintro rfl
  apply h
  unfold gpr
  rw [List.getD_eq_getElem?_getD]
  cases e : gprs[i]? with
  | none => decide
  | some r => exact List.mem_of_getElem? e
theorem gpr_inj : ∀ i j : Fin 31, gpr i = gpr j → i = j := by decide

/-- `v` after a write. -/
def upd (v : Values) (r : Register) (x : RegisterType r) : Values := fun q => if h : r = q then h ▸ x else v q
theorem upd_self {x : RegisterType r} : upd v r x r = x := by simp [upd]
theorem upd_ne {x : RegisterType r} (h : r ≠ q) : upd v r x q = v q := by simp [upd, h]

/-- The registers the settings are read from. -/
def setting (r : Register) : Bool := r matches .FeatureImpl | .SCR | .SCR_EL3 | .HCR_EL2 | .HCRX_EL2 | .SCTLR_EL1 | .SCTLR_EL2 | .CPACR_EL1 |
  .CPTR_EL2 | .CPTR_EL3 | .ZCR_EL1 | .ZCR_EL2 | .ZCR_EL3 | .__max_implemented_smeveclen | .GCSCRE0_EL1

variable [Hooks] [Cpu]

structure Settings (v : Values) (l : ArmPilot.VL) : Prop where
  size : sizeOk v
  vl : svl v = l.bits
  a64 : aa64 v = true
  fp : fpOn v = true
  little : (Functions._get_SCTLRType_E0E (sctlr v) != 0#1) = false
  gcs : controlStack v = false
  extensions : ∀ f, Cpu.has f → feat v f = true
  sve : Cpu.has .FEAT_SVE2 → sveOn v = true

theorem Settings.frame (h : Settings v l) (same : ∀ r, setting r = true → v' r = v r) : Settings v' l := by
  have f := same .FeatureImpl rfl
  have h1 := same .SCR rfl
  have h2 := same .SCR_EL3 rfl
  have h3 := same .HCR_EL2 rfl
  have h4 := same .HCRX_EL2 rfl
  have h5 := same .SCTLR_EL1 rfl
  have h6 := same .SCTLR_EL2 rfl
  have h7 := same .CPACR_EL1 rfl
  have h8 := same .CPTR_EL2 rfl
  have h9 := same .CPTR_EL3 rfl
  have z1 := same .ZCR_EL1 rfl
  have z2 := same .ZCR_EL2 rfl
  have z3 := same .ZCR_EL3 rfl
  have z4 := same .__max_implemented_smeveclen rfl
  have z5 := same .GCSCRE0_EL1 rfl
  have feats : feat v' = feat v := by funext g; simp only [feat, f]
  have a : aa64 v' = aa64 v := by simp only [aa64, feats]
  have s : scr v' = scr v := by simp only [scr, a, h1, h2]
  have ns : nonsecure v' = nonsecure v := by simp only [nonsecure, s]
  have e : el2 v' = el2 v := by simp only [el2, ns, feats, eel2, h2]
  have eh : e2h v' = e2h v := by simp only [e2h, h3]
  have tg : tge v' = tge v := by simp only [tge, h3]
  have ho : host v' = host v := by simp only [host, e, feats, eh, tg]
  have lets : el2Lets v' = el2Lets v := by funext x y; unfold el2Lets; rw [e, feats, eh, tg]
  have fp : fpOn v' = fpOn v := by simp only [fpOn, el1Lets, lets, ho, h7, h8, h9]
  have sv : sveOn v' = sveOn v := by simp only [sveOn, lower32, eel2, a, ns, el1Lets, lets, ho, feats, eh, tg, h2, h3, h7, h8, h9]
  exact {
    size := by unfold sizeOk; rw [z4]; exact h.size
    vl := by rw [← h.vl]; simp only [svl, units, ho, e, z1, z2, z3]
    a64 := a.trans h.a64
    fp := fp.trans h.fp
    little := by rw [← h.little]; simp only [sctlr, ho, h5, h6]
    gcs := by rw [← h.gcs]; simp only [controlStack, e, feats, eh, tg, h2, h4, z5]
    extensions := by rw [feats]; exact h.extensions
    sve := by rw [sv]; exact h.sve }

/-- `Related`, by the registers' values. -/
structure Rel (v : Values) (o : Sail.Outside.State) (m : ArmPilot.Machine) (t : Bool) : Prop where
  memory : Cpu.Holds o m.mem m.trace
  x : ∀ i ≤ 30, cast (gprType i) (v (gpr i)) = m.x i
  sp : v .SP_EL0 = m.sp
  pc : v ._PC = m.pc
  taken : v .__BranchTaken = t
  z : ∀ i : Fin 32, (v ._Z)[i].setWidth (seen m) = (m.z i).setWidth (seen m)
  flags : (v .PSTATE).N ++ (v .PSTATE).Z ++ (v .PSTATE).C ++ (v .PSTATE).V = m.nzcv
  dit : (v .PSTATE).DIT = .ofBool m.dit
  here : Here v
  settings : Settings v m.vl

omit [Cpu] in
theorem readReg_eq (σ : State) (r : Register) :
    readReg r σ = match σ.regs.get? r with | some v => .ok v σ | none => .error .Unreachable σ := by
  simp only [readReg, Sail.PreSail.readReg, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get]
  cases σ.regs.get? r <;> rfl
omit [Cpu] in
theorem getR (i : Nat) : Reads v (Functions.get_R i) (· = cast (gprType i) (v (gpr i))) := by
  have h := Reads.reg (v := v) (gpr i)
  revert h
  iterate 31 (rcases i with _ | i; · exact id)
  exact id

theorem related_iff : Related σ m t ↔ ∃ v, Held v σ ∧ Rel v σ.outside m t := by
  constructor
  · intro r
    let v : Values := fun q => (r.full q).choose
    have hold : Held v σ := fun q => (r.full q).choose_spec
    have at' {q x} (h : σ.regs.get? q = some x) : v q = x := Option.some.inj ((hold q).symm.trans h)
    obtain ⟨p, hp, flags, dit, el, rw, sm⟩ := r.pstate
    obtain ⟨z, hz, same⟩ := r.z
    have here : Here v := by constructor <;> rw [at' hp] <;> assumption
    have a64 : aa64 v = true := by
      cases h : aa64 v
      · exact absurd r.little ((bigEndianStops here h).not hold)
      · rfl
    have size : sizeOk v := Decidable.byContradiction fun h => (currentVLStops here h).not hold r.vl
    refine ⟨v, hold, r.memory, fun i h => ((getR i).answers hold).mp (r.x i h) |>.symm, at' r.sp, at' r.pc, at' r.taken, ?_, ?_, ?_, here, ?_⟩
    · rw [at' hz]; exact same
    · rw [at' hp]; exact flags
    · rw [at' hp]; exact dit
    · exact {
        size, a64
        vl := (((currentVL here size).answers hold).mp r.vl).symm
        fp := (((isFPEnabled here).answers hold).mp r.fp).symm
        little := (((bigEndian here a64 rfl).answers hold).mp r.little).symm
        gcs := (((gcsRead here a64).answers hold).mp r.unguarded).symm
        extensions := fun f h => (((feature f).answers hold).mp (r.extensions f h)).symm
        sve := fun h => (((isSVEEnabled here).answers hold).mp (r.sve h)).symm }
  · rintro ⟨v, hold, r⟩
    have s := r.settings
    exact {
      memory := r.memory
      x := fun i h => ((getR i).answers hold).mpr (r.x i h).symm
      sp := (hold _).trans (congrArg _ r.sp)
      pc := (hold _).trans (congrArg _ r.pc)
      taken := (hold _).trans (congrArg _ r.taken)
      z := ⟨_, hold _, r.z⟩
      vl := ((currentVL r.here s.size).answers hold).mpr s.vl.symm
      pstate := ⟨_, hold _, r.flags, r.dit, r.here.el, r.here.nRW, r.here.sm⟩
      fp := ((isFPEnabled r.here).answers hold).mpr s.fp.symm
      little := ((bigEndian r.here s.a64 rfl).answers hold).mpr s.little.symm
      unguarded := ((gcsRead r.here s.a64).answers hold).mpr s.gcs.symm
      extensions := fun f h => ((feature f).answers hold).mpr (s.extensions f h).symm
      sve := fun h => ((isSVEEnabled r.here).answers hold).mpr (s.sve h).symm
      full := fun q => ⟨_, hold q⟩ }

omit [Cpu] in
theorem Held.write (h : Held v σ) (r : Register) (x : RegisterType r) : Held (upd v r x) { σ with regs := σ.regs.insert r x } := by
  intro q
  show (σ.regs.insert r x).get? q = _
  rw [Std.ExtDHashMap.get?_insert]
  by_cases e : r = q
  · subst e; simp [upd]
  · simp [upd, e]; exact h q

end Trial
