module
public import Trial.Length
public import Std.Tactic.BVDecide
@[expose] public section

/-! What the functions of Arm's text that ask for a setting answer at EL0, in AArch64, outside
streaming mode, as functions of the registers' values. -/

namespace Trial
open Armv9 Register Functions
set_option autoImplicit true

def feat (v : Values) (f : Feature) : Bool := (v .FeatureImpl)[(num_of_Feature f).nat!]!
def aa64 (v : Values) : Bool := feat v .FEAT_AA64EL0 || feat v .FEAT_AA64EL1 || feat v .FEAT_AA64EL2 || feat v .FEAT_AA64EL3
def scr (v : Values) : BitVec 64 := if aa64 v then v .SCR_EL3 else (v .SCR).setWidth 64
def nonsecure (v : Values) : Bool := _get_SCRType_NS (scr v) == 1#1
def eel2 (v : Values) : Bool := _get_SCR_EL3_Type_EEL2 (v .SCR_EL3) == 1#1
def el2 (v : Values) : Bool := nonsecure v || (feat v .FEAT_SEL2 && eel2 v)
def e2h (v : Values) : Bool := _get_HCR_EL2_Type_E2H (v .HCR_EL2) == 1#1
def tge (v : Values) : Bool := _get_HCR_EL2_Type_TGE (v .HCR_EL2) == 1#1
/-- The kernel runs at EL2. -/
def host (v : Values) : Bool := feat v .FEAT_VHE && el2 v && e2h v && tge v

theorem beq0 (x : BitVec 1) : (x == 0#1) = !(x == 1#1) := by revert x; decide
theorem both (x y : BitVec 1) : ((x ++ y) == 3#2) = ((x == 1#1) && (y == 1#1)) := by revert x y; decide

/-- At EL0, in AArch64, outside streaming mode. -/
structure Here (v : Values) : Prop where
  el : (v .PSTATE).EL = 0b00#2
  nRW : (v .PSTATE).nRW = 0#1
  sm : (v .PSTATE).SM = 0#1

section
variable [Hooks]
theorem undefinedBool' : Reads v (undefined_bool ()) fun _ => True := .choose .bool
theorem undefinedInt' : Reads v (undefined_int ()) fun _ => True := .choose .int
theorem undefinedBits' : Reads v (undefined_bitvector n) fun _ => True := .choose (.bitvector n)
end

/-- What a call answers: closes `Reads v p ?Q`. Each lemma below is added to it. -/
scoped syntax "call" : tactic
macro_rules | `(tactic| call) => `(tactic| with_reducible first
  | exact Reads.reg _ | exact undefinedBool' | exact undefinedInt' | exact undefinedBits' | fail)
/-- One step through a program that only reads. -/
scoped macro "read1" : tactic => `(tactic| first
  | with_reducible exact Reads.pure trivial
  | with_reducible exact ReadsE.pure trivial
  | (with_reducible refine Reads.bind (Reads.assert ?_) fun _ _ => ?_; · first | (simp [*]; done) | (simp_all; done))
  | (with_reducible refine ReadsE.bind (ReadsE.lift (Reads.assert ?_)) fun _ _ => ?_; · first | (simp [*]; done) | (simp_all; done))
  | (with_reducible refine Reads.bind (Q := ?Q) ?h ?k; (case h => call); intro _ e; try subst e)
  | (with_reducible refine ReadsE.bind (Q := ?Q) (ReadsE.lift ?h) ?k; (case h => call); intro _ e; try subst e)
  | (with_reducible refine Reads.mono (Q := ?Q) ?h ?k; (case h => call); intro _ e; try subst e)
  | with_reducible refine Reads.run ?_
  | with_reducible refine ReadsE.throw ?_
  | with_reducible refine ReadsE.pure ?_
  | with_reducible refine ReadsE.bind (ReadsE.throw ?_) (Q := fun _ => False) fun _ e => e.elim
  | with_reducible refine Reads.pure ?_
  | split
  | fail)
scoped macro "tidy'" : tactic => `(tactic| ((try dsimp only); (try simp only [Here.el ‹Here _›, Here.nRW ‹Here _›, Here.sm ‹Here _›]); (try simp only [HaveEL, HaveAArch32, HaveAArch32EL, EL0, EL1, EL2, EL3, BitVec.reduceBEq, BitVec.reduceBNe, BitVec.ofNat_eq_ofNat, bind_assoc, pure_bind, Bool.false_eq_true, ite_true, ite_false, reduceIte,
  Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_and, Bool.or_true, Bool.true_or, Bool.or_false, Bool.false_or, Bool.not_true, Bool.not_false])))
scoped macro "reads" : tactic => `(tactic| (tidy'; repeat' (read1 <;> tidy')))

section
variable [Hooks] {v : Values}

theorem feature (f) : Reads v (IsFeatureImplemented f) (· = feat v f) := by unfold IsFeatureImplemented; reads; rfl
macro_rules | `(tactic| call) => `(tactic| with_reducible exact (feature _))
scoped macro "setting" : tactic => `(tactic| (reads <;> try first | rfl | (simp_all [feat, aa64, scr, nonsecure, eel2, el2, e2h, tge, host, beq0, both,
  Mk_SCRType, Mk_SCTLRType, Sail.BitVec.zeroExtend, BitVec.zeroExtend_eq_setWidth, Bool.and_assoc]; done)))
theorem haveVHE : Reads v (HaveVirtHostExt ()) (· = feat v .FEAT_VHE) := feature _
theorem haveSEL2 : Reads v (HaveSecureEL2Ext ()) (· = feat v .FEAT_SEL2) := feature _
theorem haveAArch64 : Reads v (HaveAArch64 ()) (· = aa64 v) := by unfold HaveAArch64; setting
macro_rules | `(tactic| call) => `(tactic| with_reducible first | exact haveVHE | exact haveSEL2 | exact haveAArch64)
theorem scrRead : Reads v (SCR_GEN_read ()) (· = scr v) := by unfold SCR_GEN_read; setting
macro_rules | `(tactic| call) => `(tactic| with_reducible exact scrRead)
theorem secureBelow : Reads v (IsSecureBelowEL3 ()) (· = !nonsecure v) := by unfold IsSecureBelowEL3; setting
macro_rules | `(tactic| call) => `(tactic| with_reducible exact secureBelow)
/-- Only EL0 may use AArch32 in this model. -/
theorem upperAArch64 (h : el ≠ 0b00#2) : Reads v (ELUsingAArch32 el) (· = false) := by
  have e : (el == EL0) = false := by simpa [EL0] using h
  unfold ELUsingAArch32 ELStateUsingAArch32 ELStateUsingAArch32K; simp only [HaveAArch32EL, e]; setting
theorem upper1 : Reads v (ELUsingAArch32 1#2) (· = false) := upperAArch64 (by decide)
theorem upper2 : Reads v (ELUsingAArch32 2#2) (· = false) := upperAArch64 (by decide)
theorem upper3 : Reads v (ELUsingAArch32 3#2) (· = false) := upperAArch64 (by decide)
macro_rules | `(tactic| call) => `(tactic| with_reducible first | exact upper1 | exact upper2 | exact upper3)
theorem secureEL2 : Reads v (IsSecureEL2Enabled ()) (· = (feat v .FEAT_SEL2 && eel2 v)) := by unfold IsSecureEL2Enabled; setting
macro_rules | `(tactic| call) => `(tactic| with_reducible exact secureEL2)
theorem el2Enabled : Reads v (EL2Enabled ()) (· = el2 v) := by unfold EL2Enabled; setting
macro_rules | `(tactic| call) => `(tactic| with_reducible exact el2Enabled)
theorem elInHost : Reads v (ELIsInHost 0b00#2) (· = host v) := by
  unfold ELIsInHost; simp only [both]; setting
macro_rules | `(tactic| call) => `(tactic| with_reducible exact elInHost)

end
section
variable [Hooks] {v : Values} (here : Here v)
include here

theorem isInHost : Reads v (IsInHost ()) (· = host v) := by unfold IsInHost; read1; rw [here.el]; exact elInHost
theorem usingAArch32 (h : aa64 v = true) : Reads v (UsingAArch32 ()) (· = false) := by 
  unfold UsingAArch32; simp only [bind_assoc]; read1; rw [here.nRW]; setting
macro_rules | `(tactic| call) => `(tactic| with_reducible exact (isInHost ‹_›))
macro_rules | `(tactic| call) => `(tactic| with_reducible exact (usingAArch32 ‹_› ‹_›))

theorem regime : Reads v (S1TranslationRegime__1 ()) (· = if host v then 0b10#2 else 0b01#2) := by
  unfold S1TranslationRegime__1 S1TranslationRegime; setting
macro_rules | `(tactic| call) => `(tactic| with_reducible exact (regime ‹_›))
def sctlr (v : Values) : BitVec 64 := if host v then v .SCTLR_EL2 else v .SCTLR_EL1
theorem sctlrRead : Reads v (SCTLR_read__1 ()) (· = sctlr v) := by unfold SCTLR_read__1 SCTLR_read sctlr; setting
macro_rules | `(tactic| call) => `(tactic| with_reducible exact (sctlrRead ‹_›))
/-- The byte order of any access but those one feature sends to memory instead of to a register. -/
theorem bigEndian {t : AccessType} (h : aa64 v = true) (k : (t == .AccessType_NV2) = false) :
    Reads v (BigEndian t) (· = (_get_SCTLRType_E0E (sctlr v) != 0#1)) := by
  unfold BigEndian HaveNV2Ext; simp only [k]; setting
theorem spRead : Reads v (SP_read ()) (· = v .SP_EL0) := by unfold SP_read; setting

end
end Trial
