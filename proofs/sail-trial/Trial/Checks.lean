module
public import Trial.Choices
@[expose] public section

/-! What Arm's text checks before an instruction, and when each check passes. -/

namespace Trial
open Armv9 Register Functions
set_option autoImplicit true

/-- What CPACR_EL1 and CPTR_EL2 say of EL0 in two bits: FP's or SVE's instructions run. -/
def el1Lets (v : Values) (x : BitVec 2) : Bool := host v || x == 3#2
def el2Lets (v : Values) (x : BitVec 2) (trap : BitVec 1) : Bool :=
  !el2 v || if feat v .FEAT_VHE && e2h v then x == 3#2 || (x == 1#2 && !tge v) else trap == 0#1
/-- EL0 may use FP and AdvSIMD. -/
def fpOn (v : Values) : Bool := el1Lets v (_get_CPACR_EL1_Type_FPEN (v .CPACR_EL1)) &&
  el2Lets v (_get_CPTR_EL2_Type_FPEN (v .CPTR_EL2)) (_get_CPTR_EL2_Type_TFP (v .CPTR_EL2)) && _get_CPTR_EL3_Type_TFP (v .CPTR_EL3) == 0#1
/-- EL1 runs in AArch32, so EL0 does too. -/
def lower32 (v : Values) : Bool :=
  let el3 := (nonsecure v || !feat v .FEAT_SEL2 || !eel2 v) && _get_SCR_EL3_Type_RW (v .SCR_EL3) == 0#1
  !aa64 v || el3 || ((nonsecure v || (feat v .FEAT_SEL2 && eel2 v)) && !(feat v .FEAT_VHE && e2h v && tge v) && _get_HCR_EL2_Type_RW (v .HCR_EL2) == 0#1)
/-- EL0 may use SVE. -/
def sveOn (v : Values) : Bool := feat v .FEAT_SVE && !lower32 v && el1Lets v (_get_CPACR_EL1_Type_ZEN (v .CPACR_EL1)) &&
  el2Lets v (_get_CPTR_EL2_Type_ZEN (v .CPTR_EL2)) (_get_CPTR_EL2_Type_TZ (v .CPTR_EL2)) && _get_CPTR_EL3_Type_EZ (v .CPTR_EL3) == 1#1

theorem low0 (x : BitVec 2) : (Sail.BitVec.extractLsb x 0 0 == (0#1 : BitVec 1)) = (!(x == 1#2) && !(x == 3#2)) := by revert x; decide

section
variable [Hooks] {v : Values}
theorem lowerRead (here : Here v) : Reads v (ELUsingAArch32 0b00#2) (· = lower32 v) := by
  unfold ELUsingAArch32 ELStateUsingAArch32 ELStateUsingAArch32K __UNKNOWN_boolean
  simp only [both]
  reads <;> simp only [lower32, e2h, tge, eel2, beq0] at * <;> grind

macro_rules | `(tactic| call) => `(tactic| with_reducible exact (lowerRead ‹_›))
theorem isFPEnabled (here : Here v) : Reads v (AArch64_IsFPEnabled 0b00#2) (· = fpOn v) := by
  unfold AArch64_IsFPEnabled
  simp only [low0]
  reads <;> simp_all [fpOn, el1Lets, el2Lets, e2h, tge, beq0]
macro_rules | `(tactic| call) => `(tactic| with_reducible exact (isFPEnabled ‹_›))

/-- FP and AdvSIMD instructions do not trap. -/
theorem halted : Reads v (Halted ()) fun _ => True := by
  unfold Halted EDSCR_read
  reads
macro_rules | `(tactic| call) => `(tactic| with_reducible exact halted)
theorem undefPriority : Reads v (EL3SDDUndefPriority ()) fun _ => True := by
  unfold EL3SDDUndefPriority EDSCR_read __IMPDEF_boolean
  exact .bind halted fun _ _ => .bind (.bind (.reg _) fun _ _ => .bind (.reg _) fun _ _ => .pure trivial) (Q := fun _ => True) fun _ _ =>
    .bind impDef fun _ _ => .pure trivial
macro_rules | `(tactic| call) => `(tactic| with_reducible exact undefPriority)
theorem fpTrap (here : Here v) (on : fpOn v = true) : Reads v (AArch64_CheckFPAdvSIMDTrap ()) fun _ => True := by
  simp only [fpOn, Bool.and_eq_true, el2Lets] at on
  unfold AArch64_CheckFPAdvSIMDTrap
  simp only [low0]
  reads <;> simp_all [e2h, tge]
macro_rules | `(tactic| call) => `(tactic| with_reducible exact (fpTrap ‹_› ‹_›))
theorem fpEnabled (here : Here v) (on : fpOn v = true) : Reads v (AArch64_CheckFPEnabled ()) fun _ => True := by
  have on' := on
  simp only [fpOn, Bool.and_eq_true, el1Lets] at on'
  unfold AArch64_CheckFPEnabled
  simp only [low0]
  reads <;> simp_all
macro_rules | `(tactic| call) => `(tactic| with_reducible exact (fpEnabled ‹_› ‹_›))
theorem haveSME : Reads v (HaveSME ()) (· = feat v .FEAT_SME) := feature _
theorem haveSVE : Reads v (HaveSVE ()) (· = feat v .FEAT_SVE) := feature _
macro_rules | `(tactic| call) => `(tactic| with_reducible first | exact haveSME | exact haveSVE)
theorem fullA64 (here : Here v) : Reads v (IsFullA64Enabled ()) fun _ => True := by unfold IsFullA64Enabled HaveSMEFullA64; reads
macro_rules | `(tactic| call) => `(tactic| with_reducible exact (fullA64 ‹_›))
theorem fpAdvSIMD (here : Here v) (on : fpOn v = true) : Reads v (AArch64_CheckFPAdvSIMDEnabled ()) fun _ => True := by
  unfold AArch64_CheckFPAdvSIMDEnabled; reads
theorem originalSVE (here : Here v) (h : feat v .FEAT_SVE = true) : Reads v (IsOriginalSVEEnabled 0b00#2) (· = sveOn v) := by
  unfold IsOriginalSVEEnabled
  simp only [low0]
  reads <;> simp_all [sveOn, el1Lets, el2Lets, e2h, tge, beq0]
macro_rules | `(tactic| call) => `(tactic| with_reducible exact (originalSVE ‹_› ‹_›))
theorem isSVEEnabled (here : Here v) : Reads v (IsSVEEnabled 0b00#2) (· = sveOn v) := by
  unfold IsSVEEnabled; reads; simp_all [sveOn]

theorem originalCheck (here : Here v) (fp : fpOn v = true) (on : sveOn v = true) : Reads v (CheckOriginalSVEEnabled ()) fun _ => True := by
  simp only [fpOn, sveOn, Bool.and_eq_true, el1Lets, el2Lets, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at on fp
  obtain ⟨⟨⟨⟨sve, -⟩, z1⟩, z2⟩, z3⟩ := on
  obtain ⟨⟨f1, f2⟩, f3⟩ := fp
  have sveIs := (haveSVE (v := v)).mono (P := (· = true)) fun _ e => e.trans sve
  unfold CheckOriginalSVEEnabled
  refine Reads.bind sveIs fun _ e => ?_
  subst e
  simp only [low0]
  refine .bind (.assert rfl) fun _ _ => .bind undefinedBool' fun _ _ => ?_
  refine .bind (.reg _) fun _ e => ?_
  subst e
  refine .bind (.reg _) fun _ e => ?_
  subst e
  refine .bind undefPriority fun _ _ => ?_
  rw [ite_eq_right (by simp [HaveEL, z3, f3])]
  refine .bind (Q := fun _ => True) ?a fun _ _ => .bind (.reg _) fun _ e1 => .bind (.reg _) fun _ e2 => .bind (.reg _) fun _ e3 =>
    .bind el2Enabled fun _ e4 => ?_
  case a => reads <;> simp_all
  subst e1 e2 e3 e4
  split
  · refine .bind (Q := fun _ => True) ?_ fun _ _ => ?_
    · reads <;> simp_all [e2h, tge]
    · reads <;> simp_all
  · reads <;> simp_all
macro_rules | `(tactic| call) => `(tactic| with_reducible exact (originalCheck ‹_› ‹_› ‹_›))
theorem sveEnabled (here : Here v) (fp : fpOn v = true) (on : sveOn v = true) : Reads v (CheckSVEEnabled ()) fun _ => True := by
  have : feat v .FEAT_SVE = true := by simp only [sveOn, Bool.and_eq_true] at on; exact on.1.1.1.1
  unfold CheckSVEEnabled; reads <;> simp_all
end
/-! ## Vector lengths -/

/-- The vector length EL0 is given: the least of what each level above it allows, in units of 128 bits less 1. -/
def units (v : Values) : Nat :=
  let here := if host v then (_get_ZCR_EL2_Type_LEN (v .ZCR_EL2)).toNat else if el2 v then
    min (_get_ZCR_EL1_Type_LEN (v .ZCR_EL1)).toNat (_get_ZCR_EL2_Type_LEN (v .ZCR_EL2)).toNat else (_get_ZCR_EL1_Type_LEN (v .ZCR_EL1)).toNat
  min here (_get_ZCR_EL3_Type_LEN (v .ZCR_EL3)).toNat
def svl (v : Values) : Int := 128 * ((fit (units v) : Int) + 1)
def smeUnits (v : Values) : Nat :=
  let here := if host v then (_get_SMCR_EL2_Type_LEN (v .SMCR_EL2)).toNat else if el2 v then
    min (_get_SMCR_EL1_Type_LEN (v .SMCR_EL1)).toNat (_get_SMCR_EL2_Type_LEN (v .SMCR_EL2)).toNat else (_get_SMCR_EL1_Type_LEN (v .SMCR_EL1)).toNat
  min here (_get_SMCR_EL3_Type_LEN (v .SMCR_EL3)).toNat
theorem units_lt : units v < 16 := by unfold units; dsimp only; have := (_get_ZCR_EL3_Type_LEN (v .ZCR_EL3)).isLt; omega
theorem smeUnits_lt : smeUnits v < 16 := by unfold smeUnits; dsimp only; have := (_get_SMCR_EL3_Type_LEN (v .SMCR_EL3)).isLt; omega
/-- The model's own sizes for SME, one of which it asks for. -/
def sizeOk (v : Values) : Prop := v .__max_implemented_smeveclen ∈ [128, 256, 512, 1024, 2048]
instance : Decidable (sizeOk v) := inferInstanceAs (Decidable (_ ∈ _))

section
variable [Hooks] {v : Values}

/-- With these values in the registers, `p` stops with an error. -/
def Stops (v : Values) (p : Armv9.SailM α) : Prop := ∀ σ : State, Held v σ → ∃ e σ', p σ = .error e σ'
theorem Stops.first {p : Armv9.SailM α} (h : Stops v p) : Stops v (p >>= f) := by
  intro σ hold; obtain ⟨e, σ', run⟩ := h σ hold
  exact ⟨e, σ', by simp only [Bind.bind, EStateM.bind, run]⟩
theorem Stops.later {p : Armv9.SailM α} (h : Reads v p Q) (k : ∀ a, Q a → Stops v (f a)) : Stops v (p >>= f) := by
  intro σ hold; obtain ⟨a, c, run, q⟩ := h σ hold
  obtain ⟨e, σ', run'⟩ := k a q { σ with choiceState := c } hold
  exact ⟨e, σ', by simp only [Bind.bind, EStateM.bind, run, run']⟩
theorem Stops.assert (h : c = false) : Stops v (sail_assert c s) := by subst h; exact fun σ _ => ⟨_, σ, rfl⟩
theorem Stops.not {p : Armv9.SailM α} (h : Stops v p) (hold : Held v σ) : ¬ Answers σ p a := by
  rintro ⟨σ', run⟩; obtain ⟨e, σ₁, run'⟩ := h σ hold; rw [run] at run'; cases run'
def StopsE (v : Values) (p : Armv9.SailME ε α) : Prop := Stops v (ExceptT.run p)
theorem Stops.run {p : Armv9.SailME α α} (h : StopsE v p) : Stops v (SailME.run p) := Stops.first h
theorem StopsE.first {p : Armv9.SailME ε α} {f : α → Armv9.SailME ε β} (h : StopsE v p) : StopsE v (p >>= f) := Stops.first h
theorem StopsE.lift {p : Armv9.SailM α} (h : Stops v p) : StopsE (ε := ε) v (liftM p) := Stops.first h
theorem StopsE.later {p : Armv9.SailM α} {f : α → Armv9.SailME ε β} (h : Reads v p Q) (k : ∀ a, Q a → StopsE v (f a)) : StopsE v (liftM p >>= f) := by
  intro σ hold; obtain ⟨a, c, run, q⟩ := h σ hold
  obtain ⟨e, σ', run'⟩ := k a q { σ with choiceState := c } hold
  exact ⟨e, σ', by
    show (ExceptT.lift p >>= f : Armv9.SailME ε β) σ = _
    simp only [ExceptT.lift, ExceptT.mk, Bind.bind, ExceptT.bind, ExceptT.bindCont, EStateM.bind, EStateM.map, Functor.map, run]; exact run'⟩

theorem vlRead (here : Here v) : Reads v (CurrentNSVL_read ()) (· = svl v) := by
  have (n : Int) (e : n = 128 * ((units v : Int) + 1)) : Reads v (ImplementedSVEVectorLength n) (· = svl v) := e ▸ sveLength _ units_lt
  unfold CurrentNSVL_read
  reads <;> (apply this; simp_all [units]; try omega)

theorem smeStops (h : ¬ sizeOk v) : Stops v (ImplementedSMEVectorLength n) := by
  unfold ImplementedSMEVectorLength MaxImplementedSVL
  refine .run (.later (.reg _) fun _ e => .first (.lift (.assert ?_)))
  subst e
  simpa [sizeOk, and_assoc] using h
theorem smeRead (here : Here v) (h : sizeOk v) : Reads v (CurrentSVL_read ()) fun _ => True := by
  have (n : Int) (e : n = 128 * ((smeUnits v : Int) + 1)) : Reads v (ImplementedSMEVectorLength n) fun _ => True := e ▸ smeLength _ smeUnits_lt h
  unfold CurrentSVL_read
  reads <;> (apply this; simp_all [smeUnits]; try omega)
scoped macro "stop1" : tactic => `(tactic| first
  | (with_reducible refine Stops.later (Q := ?Q) ?h ?k; (case h => call); intro _ e; try subst e)
  | split
  | fail)
theorem smeReadStops (here : Here v) (h : ¬ sizeOk v) : Stops v (CurrentSVL_read ()) := by
  unfold CurrentSVL_read
  tidy'
  repeat' ((first | stop1 | exact .first (smeStops h) | exact smeStops h) <;> tidy')
macro_rules | `(tactic| call) => `(tactic| with_reducible first | exact (smeRead ‹_› ‹_›) | exact (vlRead ‹_›))
/-- Arm's function for the vector length works out SME's first, which only succeeds for SME's own sizes. -/
theorem currentVL (here : Here v) (h : sizeOk v) : Reads v (CurrentVL_read ()) (· = svl v) := by
  unfold CurrentVL_read; reads
theorem currentVLStops (here : Here v) (h : ¬ sizeOk v) : Stops v (CurrentVL_read ()) := by
  unfold CurrentVL_read; exact .first (smeReadStops here h)

/-! ## Byte order, the guarded control stack, alignment, and branches -/

theorem noAArch64 (here : Here v) (h : aa64 v = false) : Stops v (UsingAArch32 ()) := by
  unfold UsingAArch32; tidy'
  refine .later (.reg _) fun _ e => .later haveAArch64 fun _ e' => ?_
  subst e e'
  tidy'
  rw [h]
  exact .first (.assert (by simp))
theorem bigEndianStops (here : Here v) (h : aa64 v = false) : Stops v (BigEndian .AccessType_GPR) := by
  unfold BigEndian HaveNV2Ext
  refine .later undefinedBool' fun _ _ => .later (feature _) fun _ e => ?_
  rw [ite_eq_right (by simp [show (BEq.beq AccessType.AccessType_GPR AccessType.AccessType_NV2) = false from rfl])]
  exact .first (noAArch64 here h)

def controlStack (v : Values) : Bool :=
  let chosen := _get_GCSCRE0_EL1_Type_PCRSEL (v .GCSCRE0_EL1) == 1#1
  let hcrx := feat v .FEAT_HCX && _get_SCR_EL3_Type_HXEn (v .SCR_EL3) == 1#1 && el2 v
  chosen && _get_SCR_EL3_Type_GCSEn (v .SCR_EL3) == 1#1 &&
    !(el2 v && (!tge v || !e2h v) && (!hcrx || _get_HCRX_EL2_Type_GCSEn (v .HCRX_EL2) == 0#1))
theorem gcsRead (here : Here v) (h : aa64 v = true) : Reads v (GCSPCREnabled 0b00#2) (· = controlStack v) := by
  have chosen : Reads v (GCSPCRSelected 0b00#2) (· = (_get_GCSCRE0_EL1_Type_PCRSEL (v .GCSCRE0_EL1) == 1#1)) := by
    unfold GCSPCRSelected; reads <;> simp_all
  have hcrx : Reads v (IsHCRXEL2Enabled ()) (· = (feat v .FEAT_HCX && _get_SCR_EL3_Type_HXEn (v .SCR_EL3) == 1#1 && el2 v)) := by
    unfold IsHCRXEL2Enabled HaveFeatHCX; reads <;> simp_all [beq0]
  unfold GCSPCREnabled GCSEnabled
  tidy'
  refine .bind chosen fun _ e => .bind (usingAArch32 here h) fun _ e' => ?_
  subst e e'
  tidy'
  refine .bind (.reg _) fun _ e => ?_
  subst e
  split
  · exact .pure (by simp_all [controlStack, beq0])
  tidy'
  refine .bind el2Enabled fun _ e => .bind (.reg _) fun _ e1 => .bind (.reg _) fun _ e2 => .bind hcrx fun _ e3 => .bind (.reg _) fun _ e4 => ?_
  subst e e1 e2 e3 e4
  split
  · exact .pure (by simp_all [controlStack, beq0, e2h, tge]; try grind)
  · refine .bind chosen fun _ e => .pure ?_
    subst e
    simp_all [controlStack, beq0, e2h, tge]
    try grind

theorem spAligned (here : Here v) (h : (v .SP_EL0).toNat % 16 = 0) : Reads v (CheckSPAlignment ()) fun _ => True := by
  have same : Align_bits (v .SP_EL0) 16 = v .SP_EL0 := by
    have e : Align_int (Sail.BitVec.toNatInt (v .SP_EL0)) 16 = ((v .SP_EL0).toNat : Int) := by
      have pos : 0 ≤ Sail.BitVec.toNatInt (v .SP_EL0) := Int.natCast_nonneg _
      simp only [Align_int, fdiv_int]
      rw [ite_eq_right (by simp; omega), ite_eq_right (by simp)]
      show ((BitVec.toNat (v .SP_EL0) : Int).tdiv ((16 : Nat) : Int)) * ((16 : Nat) : Int) = _
      rw [← Int.ofNat_tdiv, ← Int.natCast_mul]
      exact congrArg _ (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h))
    rw [Align_bits, e, Slice_int, Sail.get_slice_int]
    apply BitVec.eq_of_toNat_eq
    show (BitVec.extractLsb' 0 64 (BitVec.ofInt 65 ((v .SP_EL0).toNat : Int))).toNat = _
    have := (v .SP_EL0).isLt
    simp [BitVec.ofInt_natCast]
    omega
  have sp := spRead here
  unfold CheckSPAlignment
  tidy'
  refine .bind sp fun _ e => ?_
  subst e
  rw [same]
  reads <;> simp_all
theorem regimeOf : Reads v (S1TranslationRegime 0b00#2) (· = if host v then 0b10#2 else 0b01#2) := by
  unfold S1TranslationRegime; setting
macro_rules | `(tactic| call) => `(tactic| with_reducible exact regimeOf)
theorem addrTop (t : BitVec 64) : Reads v (AddrTop t true 0b00#2) fun n => n = 63 ∨ n = 55 := by
  have tbi : Reads v (EffectiveTBI t true 0b00#2) fun _ => True := by
    unfold EffectiveTBI HavePACExt
    refine .bind undefinedBits' fun _ _ => .bind undefinedBits' fun _ _ => .bind (.assert rfl) fun _ _ => .bind regimeOf fun _ e => ?_
    subst e
    cases host v
    · refine .bind upper1 fun _ e => .bind (.assert (by simp [e])) fun _ _ => .bind (Q := fun _ => True) ?_ fun _ _ => ?_ <;> reads
    · refine .bind upper2 fun _ e => .bind (.assert (by simp [e])) fun _ _ => .bind (Q := fun _ => True) ?_ fun _ _ => ?_ <;> reads
  unfold AddrTop
  refine .bind (.assert rfl) fun _ _ => .bind regimeOf fun _ e => ?_
  subst e
  cases host v
  · refine .bind upper1 fun _ e => ?_
    subst e
    refine .bind tbi fun _ _ => ?_
    split <;> exact .pure (by simp)
  · refine .bind upper2 fun _ e => ?_
    subst e
    refine .bind tbi fun _ _ => ?_
    split <;> exact .pure (by simp)
/-- Below 2^55 a branch goes where it says, whether or not the CPU ignores the top byte of addresses. -/
theorem branchAddr (here : Here v) (h : aa64 v = true) (low : t.toNat < 2 ^ 55) : Reads v (AArch64_BranchAddr t 0b00#2) (· = t) := by
  have b : (Sail.BitVec.join1 [Sail.BitVec.access t (Int.nat! 55)] == 1#1) = false := by
    have : t[55]! = false := by
      rw [getElem!_pos t 55 (by decide)]
      simp [BitVec.getElem_eq_testBit_toNat, Nat.testBit_lt_two_pow low]
    show (Sail.BitVec.join1 [BitVec.ofBool t[55]!] == 1#1) = false
    rw [this]; decide
  unfold AArch64_BranchAddr
  refine .bind (usingAArch32 here h) fun _ e => .bind (.assert (by simp [e])) fun _ _ => .bind (addrTop t) fun n e => ?_
  rcases e with rfl | rfl
  · exact .pure rfl
  · rw [ite_eq_right (by decide)]
    refine .bind (.assert rfl) fun _ _ => .bind (isInHost here) fun _ _ => ?_
    rw [ite_eq_right (by rw [b, Bool.and_false]; decide)]
    refine .pure (BitVec.eq_of_toNat_eq ?_)
    simp [Sail.BitVec.zeroExtend, Sail.BitVec.extractLsb, show Int.nat! 55 = 55 from rfl]
    omega
end
end Trial
