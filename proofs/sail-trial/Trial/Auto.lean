module
public import Trial.Bits
public import Trial.Attr
public meta import Lean.Elab.Tactic.ElabTerm
@[expose] public section

/-! `go` walks the two programs of a `Refines` goal together, one external function at a time,
splitting on every condition. What is left are equations between values. -/

namespace Trial
open Armv9 Register
set_option autoImplicit true

attribute [sail] nat!_natCast width!_self Sail.BitVec.extractLsb Sail.BitVec.zeroExtend Sail.BitVec.signExtend
  Sail.BitVec.length Armv9.sign_extend ArmPilot.sign_extend ArmPilot.extend Functions.Zeros BitVec.zero_eq BitVec.zeroExtend_eq_setWidth Functions.IsZero BitVec.extractLsb
  Int.ofNat_eq_natCast Functions.undefined_BranchType Functions.undefined_Constraint Functions.undefined_ExtendType Functions.undefined_GCSInstruction Functions.undefined_LogicalOp Functions.undefined_MemOp Functions.undefined_MoveWideOp Functions.undefined_ShiftType Functions.undefined_SystemHintOp Functions.undefined_VBitOp

@[sail] theorem nat!_ofNat (n : Nat) : (no_index (OfNat.ofNat n) : Int).nat! = OfNat.ofNat n := rfl
@[sail] theorem nat!_zero : (0 : Int).nat! = 0 := rfl
@[sail] theorem nat!_one : (1 : Int).nat! = 1 := rfl
@[sail] theorem nat!_add (a b : Nat) : ((a : Int) + b).nat! = a + b := rfl
@[sail] theorem nat!_mul (a b : Nat) : ((a : Int) * b).nat! = a * b := rfl
@[sail] theorem nat!_addLit (a n : Nat) : ((a : Int) + (no_index (OfNat.ofNat n) : Int)).nat! = a + OfNat.ofNat n := rfl
@[sail] theorem nat!_mulLit (a n : Nat) : ((a : Int) * (no_index (OfNat.ofNat n) : Int)).nat! = a * OfNat.ofNat n := rfl
@[sail] theorem width!_lit {x : BitVec v} (h : v = w) : (x.width! : BitVec w) = x.setWidth w := width!_eq h
@[sail high] theorem width!_bits {x : BitVec v} (h : n = w) : ((x.extractLsb' lo n).width! : BitVec w) = x.extractLsb' lo w := by
  subst h; exact width!_self
@[sail] theorem access' (x : BitVec w) (i : Nat) : Sail.BitVec.join1 [Sail.BitVec.access x i] = x.extractLsb' i 1 := access x i

/-- Sail's top bit, zero test and low bits. At width 0 there is only one vector. -/
@[sail] theorem msbBit (x : BitVec w) : x.extractLsb' ((w : Int) - 1).nat! 1 = .ofBool x.msb := by
  cases w with
  | zero => rw [BitVec.eq_nil x]; ext i hi; simp
  | succ n => rw [← access, access_msb x (by rw [nat!_eq (by omega)]; omega)]
@[sail] theorem isZeroBit (x : BitVec w) : Functions.IsZeroBit x = .ofBool (x == 0) := by
  simp only [Functions.IsZeroBit, sail, BitVec.zero_eq]; cases x == 0#w <;> rfl
@[sail] theorem lowBits (x : BitVec v) : ((x.extractLsb' 0 (((w : Int) - 1).nat! - 0 + 1)).width! : BitVec w) = x.setWidth w := by
  cases w with
  | zero => exact Subsingleton.elim _ _
  | succ n => exact subrange_low x (by rw [nat!_eq (by omega)]; omega)
@[sail] theorem integerLow (i : Int) : ((Functions.integer_subrange i ((w : Int) - 1) 0).width! : BitVec w) = .ofInt w i := by
  cases w with
  | zero => exact Subsingleton.elim _ _
  | succ n => exact integer_low i (by omega) (by omega)
@[sail] theorem addWithCarry' (x y : BitVec w) (c) : Functions.AddWithCarry x y c = ArmPilot.AddWithCarry x y c := by
  cases w with
  | zero => rw [BitVec.eq_nil x, BitVec.eq_nil y]; revert c; decide
  | succ n => exact addWithCarry x y c (by omega)
@[sail] theorem addInt_one (x : BitVec w) : Sail.BitVec.addInt x 1 = x + 1 := by simp [Sail.BitVec.addInt]
@[sail] theorem addInt_zero (x : BitVec w) : Sail.BitVec.addInt x 0 = x := by simp [Sail.BitVec.addInt]
@[sail] theorem addInt_lit (x : BitVec w) (n : Nat) : Sail.BitVec.addInt x (no_index (OfNat.ofNat n) : Int) = x + BitVec.ofNat w n :=
  congrArg (x + ·) (BitVec.ofInt_natCast w n)
@[sail] theorem addInt_nat (x : BitVec w) (n : Nat) : Sail.BitVec.addInt x n = x + .ofNat w n := by
  simp [Sail.BitVec.addInt, BitVec.ofInt_natCast]
@[sail] theorem nat!_pred {n : Nat} (h : 0 < n) : ((n : Int) - 1).nat! = n - 1 := by rw [nat!_eq (by omega)]; omega
@[sail] theorem nat!_addPred {a b : Nat} (h : 0 < a + b) : ((a : Int) + b - 1).nat! = a + b - 1 := by
  rw [nat!_eq (by omega)]; omega
@[sail] theorem nat!_addPredLit {a n : Nat} (h : 0 < a + n) : ((a : Int) + (no_index (OfNat.ofNat n) : Int) - 1).nat! = a + n - 1 :=
  nat!_addPred h
@[sail] theorem updateBits (x : BitVec v) (y : BitVec n) (h : hi - lo + 1 = n) :
    Sail.BitVec.updateSubrange x hi lo y.width! = Sail.BitVec.updateSubrange' x lo n y := by
  subst h; simp [Sail.BitVec.updateSubrange]
/-- Bits of an integer that is not negative. -/
theorem integer_bits {w : Nat} (i lo : Nat) {hi : Int} (h : hi - lo + 1 = w) :
    ((Functions.integer_subrange i hi lo).width! : BitVec w) = .ofNat w (i / 2 ^ lo) := by
  have e : (hi - lo + 1).nat! = w := by rw [nat!_eq (by omega)]; omega
  unfold Functions.integer_subrange Sail.get_slice_int
  simp only [nat!_natCast]
  generalize (hi - lo + 1).nat! = n at e
  subst e
  rw [width!_self]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.ofInt_natCast, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat, hk, decide_true, Bool.true_and,
    show lo + k < lo + n + 1 by omega, Nat.testBit_div_two_pow, Nat.add_comm k lo]
theorem integer_low64 (a b c : Nat) : Functions.integer_subrange (a + b * c) 63 0 = .ofNat 64 (a + b * c) := by
  rw [← Int.natCast_mul, ← Int.natCast_add, ← Nat.div_one (a + b * c)]
  exact (width!_self (w := 64)).symm.trans (integer_bits (w := 64) _ 0 (hi := 63) rfl |>.trans (by simp))
theorem integer_high64 (a b : Nat) : Functions.integer_subrange (a * b) 127 64 = .ofNat 64 (a * b / 2 ^ 64) := by
  rw [← Int.natCast_mul]
  exact (width!_self (w := 64)).symm.trans (integer_bits (w := 64) _ 64 (hi := 127) rfl)
/-- The integers of a sum or product of unsigned readings. -/
theorem ofInt_add (a b : Nat) : BitVec.ofInt w ((a : Int) + b) = BitVec.ofNat w (a + b) := by
  rw [← Int.natCast_add, BitVec.ofInt_natCast]

@[sail] theorem gtLit (a n : Nat) : ((a : Int) > (no_index (OfNat.ofNat n) : Int)) = (a > OfNat.ofNat n) :=
  propext (Int.ofNat_lt (n := n) (m := a))

section
variable [Hooks] [Cpu]

/-- The flags as Sail keeps them, one register field each. -/
theorem readFlags : Refines (fun p m => p.N = m.nzcv.extractLsb' 3 1 ∧ p.Z = m.nzcv.extractLsb' 2 1 ∧
    p.C = m.nzcv.extractLsb' 1 1 ∧ p.V = m.nzcv.extractLsb' 0 1) (readReg .PSTATE) (get : ArmPilot.SailM _) := by
  intro σ m b m' rel ok
  cases ok
  obtain ⟨p, e, nz, _⟩ := rel.pstate
  refine ⟨p, σ, ?_, by simp only [← nz]; bv_decide, rel⟩
  simp [readReg, Sail.PreSail.readReg, Bind.bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, e, Pure.pure, EStateM.pure]

theorem undefinedBool : Reports (undefined_bool ()) fun _ => True := choose .bool
theorem undefinedInt : Reports (undefined_int ()) fun _ => True := choose .int

theorem pick : Reports (internal_pick (a :: as)) fun _ => True := by
  intro σ m b m' rel ok
  cases ok
  obtain ⟨v, hold, r⟩ := related_iff.mp rel
  exact ⟨_, _, rfl, trivial, related_iff.mpr ⟨v, hold, r⟩⟩

theorem Refines.assert {R : γ → δ → Prop} {f : Unit → Armv9.SailM γ} (h : c = true) (k : Refines R (f ()) q) :
    Refines R (sail_assert c s >>= f) q := Refines.skip (assert_true h) fun _ _ => k

/-- A note for the profiler, or not. -/
theorem Refines.sample {R : γ → δ → Prop} {c : Bool} {p : Armv9.SailM Unit} {k : Armv9.SailM γ} (h : Reports p fun _ => True) (rest : Refines R k q) :
    Refines R (if c = true then p >>= fun _ => k else k) q := by
  split
  · exact .skip h fun _ _ => rest
  · exact rest

theorem Refines.sampleLast {c : Bool} {p : Armv9.SailM Unit} (h : Reports p fun _ => True) :
    Refines Eq (if c = true then p else Pure.pure ()) (Pure.pure ()) := by
  split
  · exact h.mono fun _ _ _ => rfl
  · exact .pure rfl

theorem Refines.setFlags {R : γ → δ → Prop} {k : Unit → Armv9.SailM γ} (h : f = f') (next : Refines R (k ()) (k' ())) :
    Refines R (do
      let p ← readReg .PSTATE
      writeReg PSTATE { p with N := f.extractLsb' 3 1 }
      let p ← readReg .PSTATE
      writeReg PSTATE { p with Z := f.extractLsb' 2 1 }
      let p ← readReg .PSTATE
      writeReg PSTATE { p with C := f.extractLsb' 1 1 }
      let p ← readReg .PSTATE
      let u ← writeReg PSTATE { p with V := f.extractLsb' 0 1 }
      k u) (ArmPilot.setFlags f' >>= k') := by
  subst h
  have := (writeFlags f).bind (R' := R) (f := k) (g := k') fun _ _ _ => next
  simpa only [sail, bind_assoc] using this

end

section
variable [Hooks] [El0]
theorem X_set' (hr : r ≤ 31) (hw : w ∈ [32, 64]) (h : v = v') :
    Refines Eq (Functions.X_set (r : Nat) w v) (ArmPilot.X_set r w v') := h ▸ X_set hr hw
theorem SP_set' (h : v = v') : Refines Eq (Functions.SP_set v) (ArmPilot.SP_set v') := h ▸ SP_set
theorem V_set' {r w : Nat} {v v' : BitVec w} (hr : r ≤ 31) (h : w ∈ [8, 16, 32, 64, 128]) (e : v = v') :
    Refines Eq (Functions.V_set r w v) (ArmPilot.V_set r w v') := e ▸ V_set hr h
end

/-- The same, where the slice's program ends and Sail's goes on. -/
theorem Refines.tail [Hooks] [Cpu] {R : γ → δ → Prop} {p : Armv9.SailM α} {k : α → Armv9.SailM γ} {q : ArmPilot.SailM δ}
    (h : Refines R (p >>= k) (q >>= Pure.pure)) : Refines R (p >>= k) q := by rwa [bind_pure] at h

theorem bits1 (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by bv_decide
theorem bits2 (x : BitVec 2) : x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by bv_decide
theorem bits3 (x : BitVec 3) : x = 0#3 ∨ x = 1#3 ∨ x = 2#3 ∨ x = 3#3 ∨ x = 4#3 ∨ x = 5#3 ∨ x = 6#3 ∨ x = 7#3 := by bv_decide
theorem bits4 : ∀ x : BitVec 4, x = 0#4 ∨ x = 1#4 ∨ x = 2#4 ∨ x = 3#4 ∨ x = 4#4 ∨ x = 5#4 ∨ x = 6#4 ∨ x = 7#4 ∨
    x = 8#4 ∨ x = 9#4 ∨ x = 10#4 ∨ x = 11#4 ∨ x = 12#4 ∨ x = 13#4 ∨ x = 14#4 ∨ x = 15#4 := by decide

/-- A side condition on a register number, a width or an assertion. -/
scoped macro "side" : tactic => `(tactic| first | assumption | omega | (simp; done) | (simp; omega) | (split <;> simp; done) | (simp_all; done) | (simp_all; omega) | fail)
/-- An equation or bound between the widths and positions Sail's text computes. -/
scoped macro "width" : tactic => `(tactic| first | omega | (simp (disch := omega) only [sail]; omega) | (simp (disch := omega) only [sail]; done) | fail)
/-- An equation between values. -/
scoped macro "value" : tactic => `(tactic| first
  | rfl
  | assumption
  | (simp (disch := width) only [sail]; done)
  | (simp (disch := width) only [sail]; rfl)
  | (simp (disch := width) [sail]; done)
  | (simp (disch := width) [sail, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange'] <;> bv_decide)
  | (simp (disch := width) only [sail, ← Int.natCast_mul, ← Int.natCast_add, BitVec.ofInt_natCast]; done)
  | fail)

scoped macro "tidy" : tactic => `(tactic| ((try dsimp only); (try simp only [sail, bind_assoc, pure_bind, Bool.false_eq_true, ite_true, ite_false, reduceIte,
  Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_and, Bool.or_true, Bool.true_or, Bool.or_false, Bool.false_or, Bool.not_true, Bool.not_false])))

open Lean Elab Tactic Meta in
/-- Unfold the two programs' own definitions. -/
scoped elab "heads" : tactic => liftMetaTactic1 fun g => do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let a := t.getAppArgs
  let n := a.size
  let some p ← unfoldDefinition? a[n - 2]! | throwError "Sail's program"
  let q := a[n - 1]!
  let first := q.isAppOfArity ``Bind.bind 6
  let some r ← unfoldDefinition? (if first then q.getArg! 4 else q) | throwError "the slice's program"
  let q := if first then mkAppN q.getAppFn (q.getAppArgs.set! 4 r) else r
  g.replaceTargetDefEq (mkAppN t.getAppFn ((a.set! (n - 2) p).set! (n - 1) q))

open Lean Elab Tactic Meta in
/-- The name of the function Sail's program starts with. -/
meta def firstCall : TacticM String := withMainContext do
  let a := (← instantiateMVars (← getMainTarget)).getAppArgs
  let some p := a[a.size - 2]? | throwError "no program"
  let p := if p.isAppOfArity ``Bind.bind 6 then p.getArg! 4 else p
  let .const (.str _ n) _ := p.getAppFn | throwError "no call"
  return n
/-- Fail unless Sail's program is a call of an executor, before the rules for those are tried. -/
scoped elab "atExecutor" : tactic => do unless (← firstCall).startsWith "execute_" do throwError "no executor"
/-- Fail unless Sail's program starts with a call of `f`. -/
scoped elab "atCall " f:ident : tactic => do unless (← firstCall) == f.getId.eraseMacroScopes.toString do throwError "another call"

open Lean Elab Tactic Meta in
/-- Fail unless the slice's program is a single call. -/
scoped elab "atEnd" : tactic => withMainContext do
  let some q := (← instantiateMVars (← getMainTarget)).getAppArgs.back? | throwError "no program"
  if q.isAppOfArity ``Bind.bind 6 then throwError "not the end"

scoped macro "sampling" : tactic => `(tactic| with_reducible first | exact sampleGPR | exact sampleFP | exact sampleOther | fail)

/-- One step. Files add their own helpers' rules, which are tried first. -/
scoped syntax "go1" : tactic
macro_rules | `(tactic| go1) => `(tactic| split)
macro_rules | `(tactic| go1) => `(tactic| first
  | contradiction
  | with_reducible exact Refines.reject
  | with_reducible exact Refines.rejects
  | (with_reducible refine Refines.skip undefinedBits fun _ _ => ?_)
  | (with_reducible refine Refines.skip undefinedBool fun _ _ => ?_)
  | (with_reducible refine Refines.skip undefinedInt fun _ _ => ?_)
  | (with_reducible refine Refines.skip (anyReg .SPESampleInFlight) fun _ _ => ?_)
  | (with_reducible refine Refines.sample (by sampling) ?_)
  | with_reducible exact Refines.sampleLast (by sampling)
  | (with_reducible refine Refines.skip pick fun _ _ => ?_)
  | (with_reducible refine Refines.skip unguarded fun _ _ => ?_)
  | (with_reducible refine Refines.skip writeBType fun _ _ => ?_)
  | (with_reducible refine Refines.skip HaveGCS fun _ _ => ?_)
  | (with_reducible refine Refines.skip GCSPCREnabled ?_; intro _ e; subst e)
  | (with_reducible refine Refines.skip HavePACExt fun _ _ => ?_)
  | (with_reducible refine Refines.skip FPAdvSIMD64 fun _ _ => ?_)
  | (with_reducible refine Refines.skip FPAdvSIMD fun _ _ => ?_)
  | (with_reducible refine Refines.assert (by side) ?_)
  | (with_reducible refine Refines.setFlags (by value) ?_)
  | (atEnd; with_reducible refine Refines.tail (Refines.setFlags (by value) ?_))
  | (with_reducible refine Refines.bind (X_read (by side) (by side)) ?_; intro _ _ e; subst e)
  | (with_reducible refine Refines.bind readFlags ?_; intro _ _ e; obtain ⟨_, _, _, _⟩ := e; simp only [*])
  | (with_reducible refine Refines.bind PC_read ?_; intro _ _ e; subst e)
  | with_reducible exact branchTo (by value)
  | with_reducible exact branchNotTaken
  | (with_reducible refine Refines.skip readPSTATE ?_; intro _ e; try simp only [e])
  | (with_reducible refine Refines.bind SP_read ?_; intro _ _ e; subst e)
  | (with_reducible refine Refines.bind (X_set' (by side) (by side) (by value)) ?_; intro _ _ _)
  | (atEnd; with_reducible refine Refines.tail (Refines.bind (X_set' (by side) (by side) (by value)) ?_); intro _ _ _)
  | with_reducible exact X_set' (by side) (by side) (by value)
  | with_reducible exact SP_set' (by value)
  | with_reducible exact Refines.pure (by value)
  | fail)
scoped macro "go" : tactic => `(tactic| ((tidy); (repeat' (go1 <;> tidy))))

end Trial
