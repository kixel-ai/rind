module
public import Trial.Values
public import Std.Tactic.BVDecide
@[expose] public section

/-! Rules for proving `Refines` by walking two programs together. -/

namespace Trial
open Armv9 Register
set_option autoImplicit true

variable [Hooks] [Cpu]

/-! ## Programs that only read, and writes -/

/-- A step only Sail takes, which only reads. -/
theorem reports {p : Armv9.SailM α} {P : α → Prop} (h : ∀ v m, Here v → Settings v m → Reads v p P) : Reports p P := by
  intro σ m b m' rel ok
  cases ok
  obtain ⟨v, hold, r⟩ := related_iff.mp rel
  obtain ⟨a, c, run, q⟩ := h v m.vl r.here r.settings σ hold
  exact ⟨a, _, run, q, related_iff.mpr ⟨v, hold, r⟩⟩

/-- Two programs that only read. -/
theorem refinesRead {R : α → β → Prop} {p : Armv9.SailM α} {q : ArmPilot.SailM β}
    (h : ∀ v o m b m', Rel v o m false → q m = some (b, m') → m' = m ∧ Reads v p (R · b)) : Refines R p q := by
  intro σ m b m' rel ok
  obtain ⟨v, hold, r⟩ := related_iff.mp rel
  obtain ⟨rfl, reads⟩ := h v _ m b m' r ok
  obtain ⟨a, c, run, q⟩ := reads σ hold
  exact ⟨a, _, run, q, related_iff.mpr ⟨v, hold, r⟩⟩

/-- `p` only reads, and then writes the register `r`. -/
def Writes (v : Values) (r : Register) (p : Armv9.SailM Unit) (P : RegisterType r → Prop) : Prop :=
  ∀ σ : State, Held v σ → ∃ x c, p σ = .ok () { σ with choiceState := c, regs := σ.regs.insert r x } ∧ P x
omit [Cpu] in
theorem Writes.write {P : RegisterType r → Prop} (h : P x) : Writes v r (writeReg r x) P := fun σ _ => ⟨x, σ.choiceState, rfl, h⟩
omit [Cpu] in
theorem Writes.bind {P : RegisterType r → Prop} {p : Armv9.SailM α} {f : α → Armv9.SailM Unit} (h : Reads v p Q) (k : ∀ a, Q a → Writes v r (f a) P) : Writes v r (p >>= f) P := by
  intro σ hold
  obtain ⟨a, c, run, q⟩ := h σ hold
  obtain ⟨x, c', run', y⟩ := k a q { σ with choiceState := c } hold
  exact ⟨x, c', by simp only [Bind.bind, EStateM.bind, run, run'], y⟩
theorem refinesWrite {p : Armv9.SailM Unit} {q : ArmPilot.SailM Unit}
    (h : ∀ v o m m', Rel v o m false → q m = some ((), m') → Writes v r p fun x => Rel (upd v r x) o m' false) : Refines Eq p q := by
  intro σ m b m' rel ok
  obtain ⟨v, hold, rl⟩ := related_iff.mp rel
  obtain ⟨x, c, run, q⟩ := h v _ m m' rl ok σ hold
  exact ⟨(), _, run, rfl, related_iff.mpr ⟨_, (show Held v { σ with choiceState := c } from hold).write r x, q⟩⟩

/-- Registers instructions write and `Related` says nothing about. -/
def scratch (r : Register) : Bool := r matches .SEE | .BTypeNext | .Branchtypetaken | .SPESampleClass | .SPESampleSubclass |
  .SPESampleSubclassValid | .SPESampleEvents | .SPESampleOpType
omit [Hooks] [Cpu] in
theorem scratch_gpr (s : scratch r = true) (i : Nat) : r ≠ gpr i := by
  rintro rfl
  exact absurd rfl (gpr_ne (q := gpr i) (by revert s; cases gpr i <;> decide) i)
omit [Hooks] [Cpu] in
theorem Here.frame (h : Here v) (e : v' .PSTATE = v .PSTATE) : Here v' := by constructor <;> rw [e] <;> first | exact h.el | exact h.nRW | exact h.sm
/-- `Rel` depends on nothing but the registers it names. -/
theorem Rel.frame (h : Rel v o m t) (x : ∀ i ≤ 30, v' (gpr i) = v (gpr i)) (same : ∀ r ∈ [Register.SP_EL0, ._PC, .__BranchTaken, ._Z, .PSTATE], v' r = v r)
    (s : ∀ r, setting r = true → v' r = v r) : Rel v' o m t where
  memory := h.memory
  x i le := by rw [x i le]; exact h.x i le
  sp := (same _ (by simp)).trans h.sp
  pc := (same _ (by simp)).trans h.pc
  taken := (same _ (by simp)).trans h.taken
  z := by rw [same ._Z (by simp)]; exact h.z
  flags := by rw [same .PSTATE (by simp)]; exact h.flags
  dit := by rw [same .PSTATE (by simp)]; exact h.dit
  here := h.here.frame (same _ (by simp))
  settings := h.settings.frame s
theorem Rel.scratch (h : Rel v o m t) (s : Trial.scratch r = true) {x : RegisterType r} : Rel (upd v r x) o m t :=
  h.frame (fun i _ => upd_ne (scratch_gpr s i)) (fun q hq => upd_ne (by rintro rfl; simp at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> cases s))
    (fun q hq => upd_ne (by rintro rfl; revert s hq; cases r <;> decide))
theorem Related.insert {σ : State} {r : Register} {x} (h : Related σ m t) (s : scratch r = true) :
    Related { σ with regs := σ.regs.insert r x } m t :=
  let ⟨_, hold, rl⟩ := related_iff.mp h
  related_iff.mpr ⟨_, hold.write r x, rl.scratch s⟩

omit [Hooks] [Cpu] in
theorem upd_gpr {x : RegisterType r} (h : r ∉ gprs) (i : Nat) : upd v r x (gpr i) = v (gpr i) := upd_ne (gpr_ne h i).symm
omit [Hooks] [Cpu] in
theorem settings_ne {x : RegisterType r} (h : setting r = false) (q : Register) (hq : setting q = true) : upd v r x q = v q :=
  upd_ne (by rintro rfl; rw [h] at hq; cases hq)

/-! ## Arm's functions for registers -/

omit [Hooks] [Cpu] in
theorem nat_ok {r : Nat} (h : r ≤ 31) : (decide ((r : Int) ≥ 0) && decide ((r : Int) ≤ 31)) = true := by simp; omega

theorem X_read {r w : Nat} (hr : r ≤ 31) (hw : w ∈ [8, 16, 32, 64]) : Refines Eq (Functions.X_read r w) (ArmPilot.X_read r w) := by
  refine refinesRead fun v o m b m' rel ok => ?_
  have wide : (((w : Int) - 1).nat! - 0 + 1 = w) ∧ ((w == 8) || ((w == 16) || ((w == 32) || (w == 64)))) = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  unfold Functions.X_read
  by_cases h : r = 31
  · subst h
    cases ok
    exact ⟨rfl, .bind (.assert rfl) fun _ _ => .bind (.assert wide.2) fun _ _ => .pure (by simp [Functions.Zeros])⟩
  · have e : (r == 31) = false := by simpa using h
    simp only [ArmPilot.X_read, e, Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, rfl⟩ := ok
    refine ⟨rfl, .bind (.assert (nat_ok hr)) fun _ _ => .bind (.assert wide.2) fun _ _ => ?_⟩
    rw [ite_eq_left (by simp; omega), nat!_natCast]
    refine .bind (getR r) fun _ e => .pure ?_
    rw [e, rel.x r (by omega), width!_eq wide.1]
    apply BitVec.eq_of_getLsbD_eq
    intro k hk; simp [Sail.BitVec.extractLsb, hk]; omega

omit [Cpu] in
theorem setR (i : Nat) (x : BitVec 64) : Functions.set_R i x = writeReg (gpr i) (cast (gprType i).symm x) := by
  iterate 31 (rcases i with _ | i; · rfl)
  rfl
theorem X_set {r w : Nat} {x} (hr : r ≤ 31) (hw : w ∈ [32, 64]) : Refines Eq (Functions.X_set r w x) (ArmPilot.X_set r w x) := by
  have wide : ((w == 32) || (w == 64)) = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> rfl
  unfold Functions.X_set
  by_cases h : r = 31
  · subst h
    refine reports (P := (· = ())) fun v m here s => .bind (.assert rfl) fun _ _ => .bind (.assert wide) fun _ _ => .pure rfl
  · have e : (r == 31) = false := by simpa using h
    refine refinesWrite (r := gpr r) fun v o m m' rel ok => .bind (.assert (nat_ok hr)) fun _ _ => .bind (.assert wide) fun _ _ => ?_
    simp only [ArmPilot.X_set, e, Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq, true_and] at ok
    subst ok
    rw [ite_eq_left (by simp; omega), nat!_natCast, setR]
    refine .write ?_
    have other (q : Register) (n : q ∉ gprs) {x} : upd v (gpr r) x q = v q := upd_ne (gpr_ne n r)
    exact {
      memory := rel.memory
      x := fun i le => by
        by_cases c : i = r
        · subst c; simp [upd_self, ArmPilot.Machine.writeX]; rfl
        · rw [upd_ne fun e => c (congrArg Fin.val (gpr_inj ⟨r, by omega⟩ ⟨i, by omega⟩ e)).symm]
          simp only [ArmPilot.Machine.writeX, c, ite_false]; exact rel.x i le
      sp := (other _ (by decide)).trans rel.sp
      pc := (other _ (by decide)).trans rel.pc
      taken := (other _ (by decide)).trans rel.taken
      z := by rw [other ._Z (by decide)]; exact rel.z
      flags := by rw [other .PSTATE (by decide)]; exact rel.flags
      dit := by rw [other .PSTATE (by decide)]; exact rel.dit
      here := rel.here.frame (other _ (by decide))
      settings := rel.settings.frame fun q hq => upd_ne (gpr_ne (by revert hq; cases q <;> decide) r) }

/-- After a write to a register but x0-x30, those hold what they did. -/
theorem Rel.write (rel : Rel v o m t) (r : Register) (h : r ∉ gprs ∧ setting r = false) {x : RegisterType r} {m' : ArmPilot.Machine} (n : r ≠ .PSTATE)
    (mem : m'.mem = m.mem ∧ m'.trace = m.trace ∧ m'.x = m.x ∧ m'.nzcv = m.nzcv ∧ m'.dit = m.dit ∧ m'.vl = m.vl)
    (sp : upd v r x .SP_EL0 = m'.sp) (pc : upd v r x ._PC = m'.pc) (tk : upd v r x .__BranchTaken = t')
    (z : ∀ i : Fin 32, (upd v r x ._Z)[i].setWidth (seen m) = (m'.z i).setWidth (seen m)) : Rel (upd v r x) o m' t' where
  memory := by rw [mem.1, mem.2.1]; exact rel.memory
  x i le := by rw [upd_gpr h.1, mem.2.2.1]; exact rel.x i le
  sp := sp
  pc := pc
  taken := tk
  z := by rw [show seen m' = seen m by simp only [seen, mem.2.2.2.2.2]]; exact z
  flags := by rw [upd_ne n, mem.2.2.2.1]; exact rel.flags
  dit := by rw [upd_ne n, mem.2.2.2.2.1]; exact rel.dit
  here := rel.here.frame (upd_ne n)
  settings := by rw [mem.2.2.2.2.2]; exact rel.settings.frame (settings_ne h.2)

theorem SP_read : Refines Eq (Functions.SP_read ()) (ArmPilot.SP_read ()) := refinesRead fun v o m b m' rel ok => by
  cases ok; exact ⟨rfl, (spRead rel.here).mono fun _ e => e.trans rel.sp⟩
theorem PC_read : Refines Eq (Functions.PC_read ()) (ArmPilot.PC_read ()) := refinesRead fun v o m b m' rel ok => by
  cases ok; exact ⟨rfl, (Reads.reg _).mono fun _ e => e.trans rel.pc⟩
theorem SP_set {x} : Refines Eq (Functions.SP_set x) (ArmPilot.SP_set x) := refinesWrite (r := .SP_EL0) fun v o m m' rel ok => by
  cases ok
  have done : Rel (upd v .SP_EL0 x) o { m with sp := x } false := rel.write .SP_EL0 (by decide) (by decide) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    upd_self ((upd_ne (by decide)).trans rel.pc) ((upd_ne (by decide)).trans rel.taken) (by rw [upd_ne (by decide)]; exact rel.z)
  unfold Functions.SP_set
  refine .bind (.reg _) fun _ e => ?_
  split
  · exact .write done
  · refine .bind (.reg _) fun _ e => .bind (.pure rfl) fun _ e' => ?_
    subst e e'
    rw [ite_eq_left (by rw [rel.here.el]; rfl)]
    exact .write done
theorem CheckSPAlignment : Refines Eq (Functions.CheckSPAlignment ()) (ArmPilot.CheckSPAlignment ()) := refinesRead fun v o m b m' rel ok => by
  simp only [ArmPilot.CheckSPAlignment] at ok
  split at ok
  · cases ok; rename_i h; exact ⟨rfl, (spAligned rel.here (rel.sp ▸ h)).mono fun _ _ => rfl⟩
  · cases ok

/-! ## Vector registers -/

omit [Hooks] [Cpu] in
theorem vl_ge (l : ArmPilot.VL) : 128 ≤ l.bits ∧ l.bits ≤ 2048 := by cases l <;> decide
omit [Hooks] [Cpu] in
theorem getZ (z : Vector (BitVec 2048) 32) {r : Nat} (h : r ≤ 31) : z[(r : Int).nat!]! = z[r]'(by omega) := by
  rw [nat!_natCast]; exact getElem!_pos z r (by omega)
omit [Hooks] [Cpu] in
theorem low (x : BitVec 2048) {w : Nat} (h : 0 < w) : ((Sail.BitVec.extractLsb x ((w : Int) - 1).nat! 0).width! : BitVec w) = x.setWidth w := by
  have : ((w : Int) - 1).nat! - 0 + 1 = w := by
    rw [show (w : Int) - 1 = ((w - 1 : Nat) : Int) by omega, nat!_natCast]; omega
  rw [width!_eq this]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk; simp [Sail.BitVec.extractLsb, hk]; omega
omit [Hooks] [Cpu] in
theorem lowerBits {x y : BitVec 2048} (h : x.setWidth n = y.setWidth n) (le : w ≤ n) : x.setWidth w = y.setWidth w := by
  have := congrArg (BitVec.setWidth w) h
  rwa [BitVec.setWidth_setWidth_of_le _ le, BitVec.setWidth_setWidth_of_le _ le] at this
theorem seen_ge (m : ArmPilot.Machine) : 128 ≤ seen m ∧ seen m ≤ m.vl.bits := by
  have := vl_ge m.vl
  unfold seen; split <;> omega
theorem Rel.reg {r : Nat} (rel : Rel v o m t) (h : r ≤ 31) (le : w ≤ seen m) : (((v ._Z : Vector (BitVec 2048) 32))[r]'(by omega)).setWidth w = (m.z r).setWidth w :=
  lowerBits (rel.z ⟨r, by omega⟩) le

omit [Hooks] [Cpu] in
theorem vWidth {w : Nat} (h : w ∈ [8, 16, 32, 64, 128]) : ((w == 8) || ((w == 16) || ((w == 32) || ((w == 64) || (w == 128))))) = true ∧ 0 < w ∧ w ≤ 128 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, by decide, by decide⟩
theorem V_read {r w : Nat} (hr : r ≤ 31) (hw : w ∈ [8, 16, 32, 64, 128]) : Refines Eq (Functions.V_read r w) (ArmPilot.V_read r w) :=
  refinesRead fun v o m b m' rel ok => by
    cases ok
    have ⟨ok, pos, le⟩ := vWidth hw
    refine ⟨rfl, .bind (.assert (nat_ok hr)) fun _ _ => .bind (.assert ok) fun _ _ => .bind (.reg _) fun _ e => .pure ?_⟩
    subst e
    rw [getZ _ hr, low _ pos]
    exact rel.reg hr (by have := seen_ge m; omega)

/-- `q`, where `w` is the vector length. -/
def atVL {α} (w : Nat) (q : ArmPilot.SailM α) : ArmPilot.SailM α := do
  if w = (← ArmPilot.CurrentVL_read ()) then q else ArmPilot.reject
omit [Hooks] [Cpu] in
theorem atVL_eq {q : ArmPilot.SailM α} (h : atVL w q m = some r) : w = m.vl.bits ∧ q m = some r := by
  have : atVL w q m = if w = m.vl.bits then q m else none := by
    simp only [atVL, ArmPilot.CurrentVL_read, Bind.bind, StateT.bind, Option.bind]; split <;> rfl
  rw [this] at h
  split at h
  · exact ⟨‹_›, h⟩
  · cases h
theorem Settings.length (s : Settings v l) (here : Here v) : Reads v (Functions.CurrentVL_read ()) (· = (l.bits : Int)) :=
  (currentVL here s.size).mono fun _ e => e.trans s.vl
theorem CurrentVL_read : Refines (fun (a : Int) (b : Nat) => a = b) (Functions.CurrentVL_read ()) (ArmPilot.CurrentVL_read ()) :=
  refinesRead fun v o m b m' rel ok => by cases ok; exact ⟨rfl, rel.settings.length rel.here⟩
theorem Z_read {r w : Nat} (sve : Cpu.has .FEAT_SVE2) (hr : r ≤ 31) : Refines Eq (Functions.Z_read r w) (atVL w (ArmPilot.V_read r w)) :=
  refinesRead fun v o m b m' rel ok => by
    obtain ⟨rfl, ok⟩ := atVL_eq ok
    cases ok
    have := vl_ge m.vl
    refine ⟨rfl, .bind (rel.settings.length rel.here) fun _ e => .bind (.assert (nat_ok hr)) fun _ _ => .bind (.assert (by rw [e]; exact beq_self_eq_true _)) fun _ _ =>
      .bind (.reg _) fun _ e => .pure ?_⟩
    subst e
    rw [getZ _ hr, low _ (by omega)]
    exact rel.reg hr (by simp [seen, sve])

/-- `z` with register `r` set to `x` as far as instructions can see. -/
def Puts1 (z : Vector (BitVec 2048) 32) (r n : Nat) (x : BitVec 2048) (z' : Vector (BitVec 2048) 32) : Prop :=
  ∀ i : Fin 32, z'[i].setWidth n = (if i.val = r then x else z[i]).setWidth n
theorem Rel.put {x : BitVec 2048} {r : Nat} (rel : Rel v o m false) (p : Puts1 (v ._Z) r (seen m) x z') : Rel (upd v ._Z z') o (m.writeZ r x) false :=
  rel.write ._Z (by decide) (by decide) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ((upd_ne (by decide)).trans rel.sp) ((upd_ne (by decide)).trans rel.pc)
    ((upd_ne (by decide)).trans rel.taken) fun i => by
      rw [upd_self, p i]
      simp only [ArmPilot.Machine.writeZ]
      split
      · rfl
      · exact rel.z i

omit [Hooks] [Cpu] in
theorem puts1 {z : Vector (BitVec 2048) 32} {r n : Nat} {x y : BitVec 2048} (e : y.setWidth n = x.setWidth n) :
    Puts1 z r n x (Sail.vectorUpdate z (r : Int).nat! y) := by
  intro i
  rw [nat!_natCast]
  show (z.set! r y)[i.val].setWidth n = _
  rw [Vector.getElem_set!]
  by_cases c : r = i.val
  · rw [ite_eq_left c, ite_eq_left c.symm]; exact e
  · rw [ite_eq_right c, ite_eq_right (Ne.symm c)]; rfl
omit [Hooks] [Cpu] in
/-- Bits written over the low end of a register. -/
theorem lowSet (x : BitVec 2048) {n k w : Nat} (y : BitVec w) (pos : 0 < n) (hn : n ≤ 2048) (kn : k ≤ n) {hi : Nat} (hh : hi + 1 = n) :
    (Sail.BitVec.updateSubrange x hi 0 (y.setWidth n).width!).setWidth k = (y.setWidth 2048).setWidth k := by
  subst hh
  rw [show (((y.setWidth (hi + 1)).width!) : BitVec (hi - 0 + 1)) = y.setWidth (hi + 1) from width!_self]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  have : i < 2048 := by omega
  have : i < hi + 1 := by omega
  simp [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', *]
omit [Cpu] in
/-- The end of `V_set`: it keeps the bits past the first `n`, or not. -/
def vPut (r : Nat) (x : BitVec w) (n : Int) : Armv9.SailM Unit := do
  if (← Functions.ConstrainUnpredictableBool .Unpredictable_SVEZEROUPPER)
  then writeReg _Z (Sail.vectorUpdate (← readReg _Z) (r : Int).nat! (Sail.BitVec.zeroExtend x Functions.MAX_VL))
  else writeReg _Z (Sail.vectorUpdate (← readReg _Z) (r : Int).nat! (Sail.BitVec.updateSubrange (← readReg _Z)[(r : Int).nat!]! (n - 1).nat! 0 (Sail.BitVec.zeroExtend x n.nat!).width!))
theorem V_set {r w : Nat} {x} (hr : r ≤ 31) (hw : w ∈ [8, 16, 32, 64, 128]) : Refines Eq (Functions.V_set r w x) (ArmPilot.V_set r w x) :=
  refinesWrite (r := ._Z) fun v o m m' rel ok => by
    cases ok
    have ⟨ok, pos, le⟩ := vWidth hw
    have g := seen_ge m
    have ge := vl_ge m.vl
    unfold Functions.V_set
    refine .bind (rel.settings.length rel.here) fun _ e => .bind (.assert (nat_ok hr)) fun _ _ => .bind (.assert ok) fun _ _ => .bind (.reg _) fun _ e' => ?_
    subst e e'
    rw [rel.here.el]
    refine .bind (isSVEEnabled rel.here) fun _ e => ?_
    subst e
    have rest (n : Nat) (h1 : 128 ≤ n) (h2 : n ≤ 2048) (h3 : seen m ≤ n) : Writes v ._Z (vPut r x n) fun z => Rel (upd v ._Z z) o (m.writeZ r (x.setWidth 2048)) false := by
      refine .bind undefinedBool' fun _ _ => ?_
      split
      · refine .bind (.reg _) fun _ e => .write ?_
        subst e
        exact rel.put (puts1 rfl)
      · refine .bind (.reg _) fun _ e => .bind (.reg _) fun _ e' => .write ?_
        subst e e'
        refine rel.put (puts1 ?_)
        rw [nat!_natCast]
        exact lowSet _ x (n := n) (by omega) h2 h3 (by rw [show (n : Int) - 1 = ((n - 1 : Nat) : Int) by omega, nat!_natCast]; omega)
    split
    · exact .bind (Q := (· = _)) (.pure rfl) fun _ e => e ▸ rest _ ge.1 ge.2 g.2
    · rename_i off
      refine .bind (Q := (· = _)) (.pure rfl) fun _ e => e ▸ rest 128 (by omega) (by omega) ?_
      have : Cpu.has .FEAT_SVE2 = false := by
        cases c : Cpu.has .FEAT_SVE2
        · rfl
        · exact absurd (rel.settings.sve c) off
      simp [seen, this]
theorem Z_set {r w : Nat} {x} (hr : r ≤ 31) : Refines Eq (Functions.Z_set r w x) (atVL w (ArmPilot.V_set r w x)) :=
  refinesWrite (r := ._Z) fun v o m m' rel ok => by
    obtain ⟨rfl, ok⟩ := atVL_eq ok
    cases ok
    have g := seen_ge m
    have ge := vl_ge m.vl
    unfold Functions.Z_set
    refine .bind (rel.settings.length rel.here) fun _ e => .bind (.assert (nat_ok hr)) fun _ _ => .bind (.assert (by rw [e]; exact beq_self_eq_true _)) fun _ _ =>
      .bind undefinedBool' fun _ _ => ?_
    split
    · refine .bind (.reg _) fun _ e => .write ?_
      subst e
      exact rel.put (puts1 rfl)
    · refine .bind (.reg _) fun _ e => .bind (.reg _) fun _ e' => .write ?_
      subst e e'
      refine rel.put (puts1 ?_)
      have := lowSet ((v ._Z : Vector (BitVec 2048) 32)[(r : Int).nat!]!) x (n := m.vl.bits) (k := seen m) (hi := ((m.vl.bits : Int) - 1).nat!) (by omega) (by omega) g.2
        (by rw [show (m.vl.bits : Int) - 1 = ((m.vl.bits - 1 : Nat) : Int) by omega, nat!_natCast]; omega)
      rwa [BitVec.setWidth_eq] at this

/-! ## Rules -/

theorem Refines.pure {R : α → β → Prop} (h : R a b) : Refines R (Pure.pure a) (Pure.pure b) := by
  intro σ m b' m' rel ok
  cases ok
  exact ⟨a, σ, rfl, h, rel⟩

theorem Refines.bind {R : α → β → Prop} {R' : γ → δ → Prop} {f : α → Armv9.SailM γ} {g : β → ArmPilot.SailM δ}
    (h : Refines R p q) (k : ∀ a b, R a b → Refines R' (f a) (g b)) : Refines R' (p >>= f) (q >>= g) := by
  intro σ m c m' rel ok
  cases e : q m with
  | none => simp [Bind.bind, StateT.bind, e] at ok
  | some r =>
    obtain ⟨b, m₁⟩ := r
    obtain ⟨a, σ₁, run, r, rel₁⟩ := h σ m b m₁ rel e
    simp only [Bind.bind, StateT.bind, e, Option.bind] at ok
    obtain ⟨c', σ₂, run₂, r₂, rel₂⟩ := k a b r σ₁ m₁ c m' rel₁ ok
    exact ⟨c', σ₂, by simp [Bind.bind, EStateM.bind, run, run₂], r₂, rel₂⟩

theorem Refines.width {R : BitVec v → β → Prop} {R' : BitVec w → β → Prop} (h : Refines R p q)
    (k : ∀ a b, R a b → R' a.width! b) : Refines R' p.width! q := by
  intro σ m b m' rel ok
  obtain ⟨a, σ', run, r, rel'⟩ := h σ m b m' rel ok
  exact ⟨a.width!, σ', by simp [EStateM.width!, Bind.bind, EStateM.bind, run, Pure.pure, EStateM.pure], k _ _ r, rel'⟩

/-- A step only Sail takes. -/
theorem Refines.skip {P : α → Prop} {R : γ → δ → Prop} {f : α → Armv9.SailM γ}
    (h : Reports p P) (k : ∀ a, P a → Refines R (f a) q) : Refines R (p >>= f) q := by
  have : q = Pure.pure () >>= fun _ => q := by simp
  rw [this]
  exact h.bind fun a _ r => k a r

theorem Refines.reject {R : α → β → Prop} : Refines R p ArmPilot.reject := by
  intro _ _ _ _ _ ok; cases ok
theorem Refines.rejects {R : α → β → Prop} : Refines R p (ArmPilot.reject >>= f) := by
  intro _ _ _ _ _ ok; cases ok

theorem Refines.never {R : α → β → Prop} (h : ∀ m, q m = none) : Refines R p q := by
  intro _ m _ _ _ ok; rw [h] at ok; cases ok

theorem Refines.mono {R S : α → β → Prop} (h : Refines R p q) (i : ∀ a b, R a b → S a b) : Refines S p q := by
  intro σ m b m' rel ok
  obtain ⟨a, σ', run, r, rel'⟩ := h σ m b m' rel ok
  exact ⟨a, σ', run, i _ _ r, rel'⟩

/-- `undefined_*` draws from the choice state, which nothing reads. -/
theorem choose (p : Sail.Primitive) : Reports (Sail.PreSail.choose (ue := exception) p) fun _ => True := by
  intro σ m b m' rel ok
  cases ok
  obtain ⟨v, hold, r⟩ := related_iff.mp rel
  exact ⟨_, _, rfl, trivial, related_iff.mpr ⟨v, hold, r⟩⟩

theorem undefinedBits : Reports (undefined_bitvector n) fun _ => True := choose (.bitvector n)

omit [Cpu] in
theorem assert_pure (h : b = true) : sail_assert b s = (Pure.pure () : Armv9.SailM Unit) := by subst h; rfl

theorem assert_true (h : c = true) : Reports (sail_assert c s) fun _ => True := by
  subst h; exact Refines.pure trivial


/-! ## Settings -/

theorem scratchWrite {r : Register} {x} (s : scratch r = true) : Reports (writeReg r x) fun _ => True := by
  intro σ m b m' rel ok
  cases ok
  exact ⟨_, _, rfl, trivial, rel.insert s⟩
/-- Branch target identification for the next instruction, which only guarded pages use. -/
theorem writeBType {x} : Reports (writeReg .BTypeNext x) fun _ => True := scratchWrite rfl
theorem anyReg (r : Register) : Reports (readReg r) fun _ => True := reports fun _ _ _ _ => (Reads.reg r).mono fun _ _ => trivial
theorem unguarded : Reports (readReg .InGuardedPage) fun _ => True := anyReg _
theorem readFPCR : Reports (readReg .FPCR) fun _ => True := anyReg _
theorem readPSTATE : Reports (readReg .PSTATE) fun p => p.EL = 0b00#2 := reports fun _ _ here _ => (Reads.reg _).mono fun _ e => e ▸ here.el

theorem hasFeature {f} (h : Cpu.has f) : Reports (Functions.IsFeatureImplemented f) (· = true) :=
  reports fun _ _ _ s => (feature f).mono fun _ e => e.trans (s.extensions f h)
theorem anyFeature (f) : Reports (Functions.IsFeatureImplemented f) fun _ => True := reports fun _ _ _ _ => (feature f).mono fun _ _ => trivial
theorem HaveSHA1Ext (h : Cpu.has .FEAT_SHA1) : Reports (Functions.HaveSHA1Ext ()) (· = true) := hasFeature h
theorem HaveSHA256Ext (h : Cpu.has .FEAT_SHA256) : Reports (Functions.HaveSHA256Ext ()) (· = true) := hasFeature h
theorem HaveSHA512Ext (h : Cpu.has .FEAT_SHA512) : Reports (Functions.HaveSHA512Ext ()) (· = true) := hasFeature h
theorem HaveSHA3Ext (h : Cpu.has .FEAT_SHA3) : Reports (Functions.HaveSHA3Ext ()) (· = true) := hasFeature h
theorem HaveAESExt (h : Cpu.has .FEAT_AES) : Reports (Functions.HaveAESExt ()) (· = true) := hasFeature h
theorem HaveBit128PMULLExt (h : Cpu.has .FEAT_PMULL) : Reports (Functions.HaveBit128PMULLExt ()) (· = true) := hasFeature h
theorem HaveSVE2 (h : Cpu.has .FEAT_SVE2) : Reports (Functions.HaveSVE2 ()) (· = true) := hasFeature h
theorem HaveSME : Reports (Functions.HaveSME ()) fun _ => True := anyFeature _
theorem HaveAltFP : Reports (Functions.HaveAltFP ()) fun _ => True := anyFeature _
theorem HaveLSE2Ext : Reports (Functions.HaveLSE2Ext ()) fun _ => True := anyFeature _
theorem HaveGCS : Reports (Functions.HaveGCS ()) fun _ => True := anyFeature _
theorem HavePACExt : Reports (Functions.HavePACExt ()) fun _ => True := anyFeature _
theorem UsingAArch32 : Reports (Functions.UsingAArch32 ()) (· = false) := reports fun _ _ here s => usingAArch32 here s.a64
theorem GCSPCREnabled : Reports (Functions.GCSPCREnabled 0b00#2) (· = false) := reports fun _ _ here s => (gcsRead here s.a64).mono fun _ e => e.trans s.gcs
theorem BigEndian {t : AccessType} (k : (t == .AccessType_NV2) = false) : Reports (Functions.BigEndian t) (· = false) := reports fun _ _ here s => (bigEndian here s.a64 k).mono fun _ e => e.trans s.little
theorem FPAdvSIMD : Reports (Functions.AArch64_CheckFPAdvSIMDEnabled ()) fun _ => True := reports fun _ _ here s => fpAdvSIMD here s.fp
theorem FPAdvSIMD64 : Reports (Functions.CheckFPAdvSIMDEnabled64 ()) fun _ => True := FPAdvSIMD
theorem FPEnabled64 : Reports (Functions.CheckFPEnabled64 ()) fun _ => True := reports fun _ _ here s => fpEnabled here s.fp
theorem SVEEnabled (h : Cpu.has .FEAT_SVE2) : Reports (Functions.CheckSVEEnabled ()) fun _ => True := reports fun _ _ here s => sveEnabled here s.fp (s.sve h)

/-- What the profiler notes of a data access, in registers of its own. -/
theorem sampleGPR : Reports (Functions.SPESampleGeneralPurposeLoadStore ()) fun _ => True := by
  unfold Functions.SPESampleGeneralPurposeLoadStore
  exact .skip (scratchWrite rfl) fun _ _ => .skip (anyReg _) fun _ _ => .skip (scratchWrite rfl) fun _ _ => scratchWrite rfl
theorem sampleFP : Reports (Functions.SPESampleSIMDFPLoadStore ()) fun _ => True := by
  unfold Functions.SPESampleSIMDFPLoadStore
  exact .skip (scratchWrite rfl) fun _ _ => .skip (anyReg _) fun _ _ => .skip (scratchWrite rfl) fun _ _ => scratchWrite rfl

theorem sampleOther : Reports (Functions.SPESampleAddOpOther c t) fun _ => True := by
  unfold Functions.SPESampleAddOpOther Functions.SPESampleAddOpOther__1
  exact .skip (anyReg _) fun _ _ => .skip (scratchWrite rfl) fun _ _ => .skip (scratchWrite rfl) fun _ _ => .skip (anyReg _) fun _ _ =>
    .skip (scratchWrite rfl) fun _ _ => scratchWrite rfl

/-- Sail writes the four flags one at a time. -/
theorem writeFlags (f : BitVec 4) :
    Refines Eq (do
      writeReg PSTATE { (← readReg .PSTATE) with N := Sail.BitVec.extractLsb f 3 3 }
      writeReg PSTATE { (← readReg .PSTATE) with Z := Sail.BitVec.extractLsb f 2 2 }
      writeReg PSTATE { (← readReg .PSTATE) with C := Sail.BitVec.extractLsb f 1 1 }
      writeReg PSTATE { (← readReg .PSTATE) with V := Sail.BitVec.extractLsb f 0 0 }) (ArmPilot.setFlags f) := by
  have step (u : ProcState → ProcState) (g : BitVec 4 → BitVec 4)
      (keep : ∀ p, (u p).DIT = p.DIT ∧ (u p).EL = p.EL ∧ (u p).nRW = p.nRW ∧ (u p).SM = p.SM)
      (set : ∀ p, (u p).N ++ (u p).Z ++ (u p).C ++ (u p).V = g (p.N ++ p.Z ++ p.C ++ p.V)) :
      Refines Eq (do writeReg PSTATE (u (← readReg .PSTATE))) (fun m => some ((), { m with nzcv := g m.nzcv })) :=
    refinesWrite (r := .PSTATE) fun v o m m' rel ok => by
      cases ok
      refine .bind (.reg _) fun _ e => .write ?_
      subst e
      have k := keep (v .PSTATE)
      exact {
        memory := rel.memory
        x := fun i le => by rw [upd_gpr (by decide)]; exact rel.x i le
        sp := (upd_ne (by decide)).trans rel.sp
        pc := (upd_ne (by decide)).trans rel.pc
        taken := (upd_ne (by decide)).trans rel.taken
        z := by rw [upd_ne (by decide)]; exact rel.z
        flags := by rw [upd_self, set, rel.flags]
        dit := by rw [upd_self, k.1]; exact rel.dit
        here := by constructor <;> rw [upd_self] <;> first | exact k.2.1.trans rel.here.el | exact k.2.2.1.trans rel.here.nRW | exact k.2.2.2.trans rel.here.sm
        settings := rel.settings.frame (settings_ne (by decide)) }
  have a := step (fun p => { p with N := Sail.BitVec.extractLsb f 3 3 }) (fun n => (n &&& 7#4) ||| (f &&& 8#4)) (fun _ => ⟨rfl, rfl, rfl, rfl⟩)
    (fun p => by simp only [Sail.BitVec.extractLsb]; bv_decide)
  have b := step (fun p => { p with Z := Sail.BitVec.extractLsb f 2 2 }) (fun n => (n &&& 11#4) ||| (f &&& 4#4)) (fun _ => ⟨rfl, rfl, rfl, rfl⟩)
    (fun p => by simp only [Sail.BitVec.extractLsb]; bv_decide)
  have c := step (fun p => { p with C := Sail.BitVec.extractLsb f 1 1 }) (fun n => (n &&& 13#4) ||| (f &&& 2#4)) (fun _ => ⟨rfl, rfl, rfl, rfl⟩)
    (fun p => by simp only [Sail.BitVec.extractLsb]; bv_decide)
  have d := step (fun p => { p with V := Sail.BitVec.extractLsb f 0 0 }) (fun n => (n &&& 14#4) ||| (f &&& 1#4)) (fun _ => ⟨rfl, rfl, rfl, rfl⟩)
    (fun p => by simp only [Sail.BitVec.extractLsb]; bv_decide)
  have all := a.bind fun _ _ _ => b.bind fun _ _ _ => c.bind fun _ _ _ => d
  simp only [bind_assoc] at all
  intro σ m b m' rel ok
  refine all σ m b m' rel (.trans ?_ ok)
  show some ((), { m with nzcv := _ }) = some ((), { m with nzcv := f })
  congr 3
  bv_decide

/-! ## Branches and the end of a step -/

/-- The end of Sail's step, and then forget whether this instruction branched. -/
def finish : Armv9.SailM Unit := do
  if ← readReg .__BranchTaken then pure () else writeReg ._PC ((← readReg ._PC) + 4)
  writeReg .__BranchTaken false
/-- A step's end: the slice's own branches write the PC, and Sail's step adds 4 after the others. -/
def next : ArmPilot.SailM Unit := fun m => some ((), { m with pc := m.pc + 4 })
/-- Go on only below 2^55. -/
def lowPc : ArmPilot.SailM Unit := fun m => if m.pc.toNat < 2 ^ 55 then some ((), m) else none

theorem Rel.jump (rel : Rel v o m t) {a : BitVec 64} : Rel (upd v ._PC a) o { m with pc := a } t :=
  rel.write ._PC (by decide) (by decide) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ((upd_ne (by decide)).trans rel.sp) upd_self
    ((upd_ne (by decide)).trans rel.taken) (by rw [upd_ne (by decide)]; exact rel.z)
theorem Rel.mark (rel : Rel v o m t) {t' : Bool} : Rel (upd v .__BranchTaken t') o m t' :=
  rel.write .__BranchTaken (by decide) (by decide) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ((upd_ne (by decide)).trans rel.sp)
    ((upd_ne (by decide)).trans rel.pc) upd_self (by rw [upd_ne (by decide)]; exact rel.z)
theorem Related.mark {σ : State} (h : Related σ m t) (t' : Bool) : Related { σ with regs := σ.regs.insert .__BranchTaken t' } m t' :=
  let ⟨_, hold, rl⟩ := related_iff.mp h
  related_iff.mpr ⟨_, hold.write _ _, rl.mark⟩
theorem Related.jump {σ : State} (h : Related σ m t) (a : BitVec 64) : Related { σ with regs := σ.regs.insert ._PC a } { m with pc := a } t :=
  let ⟨_, hold, rl⟩ := related_iff.mp h
  related_iff.mpr ⟨_, hold.write _ _, rl.jump⟩

omit [Cpu] in
theorem finish_taken {σ : State} (h : σ.regs.get? .__BranchTaken = some true) :
    finish σ = .ok () { σ with regs := σ.regs.insert .__BranchTaken false } := by
  simp only [finish, bind, EStateM.bind, readReg_eq, h]; rfl
omit [Cpu] in
theorem finish_not {σ : State} (h : σ.regs.get? .__BranchTaken = some false) (pc : σ.regs.get? ._PC = some a) :
    finish σ = .ok () { σ with regs := (σ.regs.insert ._PC (a + 4#64)).insert .__BranchTaken false } := by
  simp only [finish, bind, EStateM.bind, readReg_eq, h]
  rw [ite_eq_right (by decide)]
  simp only [EStateM.bind, readReg_eq, pc]; rfl

theorem nextInstruction : Refines Eq finish next := by
  intro σ m _ m' rel ok
  cases ok
  exact ⟨(), _, finish_not rel.taken rel.pc, rfl, (rel.jump _).mark false⟩
/-- The end of `BranchTo`, and then of the step. -/
theorem jump {a : BitVec 64} : Refines Eq (do writeReg ._PC a; writeReg .__BranchTaken true; finish) (fun m => some ((), { m with pc := a })) := by
  intro σ m _ m' rel ok
  cases ok
  have r := (rel.jump a).mark true
  exact ⟨(), _, finish_taken r.taken, rfl, r.mark false⟩

end Trial

namespace Trial
open Armv9 Register
set_option autoImplicit true
variable [Hooks] [El0]
theorem accDescGPR : Reports (Functions.CreateAccDescGPR o a b c) (·.acctype = .AccessType_GPR) := by
  unfold Functions.CreateAccDescGPR Functions.HaveTME
  refine .skip El0.NewAccDesc fun d e => ?_
  split <;> simp only [pure_bind]
  · exact .skip (anyFeature _) fun _ _ => .skip (anyReg _) fun _ _ => .pure e
  · exact .skip (anyReg _) fun _ _ => .skip (anyFeature _) fun _ _ => .skip (anyReg _) fun _ _ => .pure e
theorem accDescASIMD : Reports (Functions.CreateAccDescASIMD o a b) (·.acctype = .AccessType_ASIMD) := by
  unfold Functions.CreateAccDescASIMD Functions.HaveTME Functions.InStreamingMode
  refine .skip El0.NewAccDesc fun d e => ?_
  simp only [bind_assoc, pure_bind]
  refine .skip HaveSME fun _ _ => .skip (anyReg _) fun _ _ => 
    .skip (P := fun _ => True) (reports fun _ _ _ _ => impDefTags) fun _ _ => ?_
  split <;> simp only [pure_bind] <;> exact .skip (anyFeature _) fun _ _ => .skip (anyReg _) fun _ _ => .pure e
theorem branchTo {t t' : BitVec 64} (h : t = t') :
    Refines Eq (Functions.BranchTo t b c >>= fun _ => finish) (ArmPilot.BranchTo t' b' c' >>= fun _ => lowPc) := by
  subst h
  intro σ m u m' rel ok
  have low : t.toNat < 2 ^ 55 ∧ m' = { m with pc := t } := by
    by_cases low : t.toNat < 2 ^ 55
    · refine ⟨low, ?_⟩
      have : (some ((), { m with pc := t }) : Option (Unit × ArmPilot.Machine)) = some (u, m') := by
        rw [← ok]; simp [Bind.bind, StateT.bind, ArmPilot.BranchTo, lowPc, low]
      cases this; rfl
    · exfalso; revert ok; simp [Bind.bind, StateT.bind, ArmPilot.BranchTo, lowPc, low]
  obtain ⟨low, rfl⟩ := low
  refine (?_ : Refines Eq _ (fun m => some ((), { m with pc := t }))) σ m u _ rel rfl
  unfold Functions.BranchTo Functions.Hint_Branch
  simp only [bind_assoc]
  refine .skip (scratchWrite rfl) fun _ _ => ?_
  rw [ite_eq_right (show ¬(Sail.BitVec.length t == 32) = true from Bool.false_ne_true)]
  simp only [bind_assoc]
  refine .skip UsingAArch32 fun _ e => .skip (assert_true (by rw [e]; rfl)) fun _ _ => .skip readPSTATE fun p e => ?_
  rw [e, show Sail.BitVec.extractLsb t 63 0 = t from BitVec.extractLsb'_eq_self]
  refine .skip (reports fun _ _ here s => branchAddr here s.a64 low) fun _ e => ?_
  rw [e]
  have rest : Refines Eq (do
      let u ← (do if ← Functions.HaveStatisticalProfiling () then do Hooks.SPEBranch t b c true; writeReg ._PC t else writeReg ._PC t)
      writeReg .__BranchTaken true
      finish) (fun m => some ((), { m with pc := t })) :=
    by
      simp only [bind_assoc]
      refine .skip (anyFeature _) fun _ _ => ?_
      split
      · simp only [bind_assoc]; exact .skip El0.SPEBranch fun _ _ => jump
      · exact jump
  simp only [bind_assoc] at rest
  refine .skip (anyFeature _) fun _ _ => ?_
  split
  · simp only [bind_assoc]; exact .skip El0.BRBEBranch fun _ _ => rest
  · simp only [bind_assoc]; exact rest
theorem branchNotTaken :
    Refines Eq (Functions.BranchNotTaken b c >>= fun _ => finish) (ArmPilot.BranchNotTaken b' c' >>= fun _ => lowPc) := by
  intro σ m u m' rel ok
  have : m' = { m with pc := m.pc + 4 } := by
    revert ok
    simp only [Bind.bind, StateT.bind, ArmPilot.BranchNotTaken, lowPc, Option.bind]
    split <;> simp_all
  subst this
  refine (?_ : Refines Eq _ next) σ m u _ rel rfl
  unfold Functions.BranchNotTaken
  simp only [bind_assoc]
  refine .skip (anyFeature _) fun _ _ => ?_
  split
  · simp only [bind_assoc]
    exact .skip undefinedBits fun _ _ => .skip El0.SPEBranch fun _ _ => nextInstruction
  · simp only [pure_bind]; exact nextInstruction
end Trial
