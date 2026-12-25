module
public import Trial.Forms.Integer
public import Trial.Vector
@[expose] public section

/-! Integer instructions whose text in Sail has a loop. -/

namespace Trial
set_option maxHeartbeats 4000000
open scoped Sail
open Armv9 Register

/-- Sail's search for the highest set bit, as Lean's search in a list. -/
theorem search (x : BitVec w) (l : List Int) :
    ExceptM.run (do
      let _ ← forIn l () fun i _ => do
        if (Sail.BitVec.join1 [Sail.BitVec.access x i.nat!] == 1#1) = true then throw i else Pure.pure ()
        Pure.pure (ForInStep.yield ())
      Pure.pure (-1)) = (l.find? fun i => x.getLsbD i.nat!).getD (-1) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have bit : (Sail.BitVec.join1 [Sail.BitVec.access x i.nat!] == 1#1) = x.getLsbD i.nat! := by
      rw [access, Bool.eq_iff_iff, beq_iff_eq]
      constructor
      · intro h; simpa using congrArg (BitVec.getLsbD · 0) h
      · intro h; apply BitVec.eq_of_getLsbD_eq; intro k hk; obtain rfl : k = 0 := by omega
        simpa using h
    simp only [List.forIn_cons, bit, List.find?_cons]
    cases x.getLsbD i.nat!
    · simpa using ih
    · rfl

theorem highestSetBit (x : BitVec w) : Functions.HighestSetBit x =
    (((List.range w).find? fun k => x.getLsbD (w - 1 - k)).map fun k : Nat => (w : Int) - 1 - (k : Int)).getD (-1) := by
  unfold Functions.HighestSetBit
  have values : Sail.IntRange.values { start := (w : Int) - 1, stop := 0, step := -1, step_pos := by decide } =
      (List.range w).map fun k : Nat => (w : Int) - 1 - k := by
    simp only [Sail.IntRange.values]
    rw [show ((0 - ((w : Int) - 1)).fdiv (-1) + 1).toNat = w by
      rw [Int.fdiv_eq_ediv_of_dvd ⟨-(0 - ((w : Int) - 1)), by omega⟩]; omega]
    exact List.map_congr_left fun k _ => by omega
  refine (Eq.trans ?_ (search x (Sail.IntRange.values { start := (w : Int) - 1, stop := 0, step := -1, step_pos := by decide }))).trans ?_
  · rfl
  · rw [values, List.find?_map]
    have same : ∀ k ∈ List.range w, ((fun i : Int => x.getLsbD i.nat!) ∘ fun k : Nat => (w : Int) - 1 - k) k = x.getLsbD (w - 1 - k) := by
      intro k hk
      rw [List.mem_range] at hk
      simp only [Function.comp]; rw [nat!_eq (by omega)]; congr 1; omega
    generalize List.range w = l at same
    induction l with
    | nil => rfl
    | cons k l ih =>
      simp only [List.find?_cons, same k (by simp)]
      split
      · rfl
      · exact ih fun k hk => same k (List.mem_cons_of_mem _ hk)

/-- Sail counts leading zeros as the slice does. -/
theorem countLeadingZeros (x : BitVec w) : Functions.CountLeadingZeroBits x = (x.clz.toNat : Int) := by
  simp only [Functions.CountLeadingZeroBits, highestSetBit, Sail.BitVec.length]
  by_cases zero : x = 0#w
  · rw [List.find?_range_eq_none.mpr (by simp [zero]), BitVec.clz_eq_iff_eq_zero.mpr zero]
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt Nat.lt_two_pow_self]
    try omega
  · have pos : 0 < w := by
      rcases Nat.eq_zero_or_pos w with rfl | h
      · exact absurd (BitVec.eq_nil x) (by simpa using zero)
      · exact h
    have lt : x.clz.toNat < w := by
      have := BitVec.clz_lt_iff_ne_zero.mpr zero
      simpa [BitVec.lt_def, Nat.mod_eq_of_lt Nat.lt_two_pow_self] using this
    have first : (List.range w).find? (fun k => x.getLsbD (w - 1 - k)) = some x.clz.toNat := by
      refine List.find?_range_eq_some.mpr ⟨BitVec.getLsbD_true_clz_of_ne_zero pos zero, by simpa using lt, fun j hj => ?_⟩
      have := BitVec.toNat_lt_two_pow_sub_clz (x := x)
      simp only [Bool.not_eq_true']
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [first, Option.map_some, Option.getD_some]; omega

/-- The highest bit of a bit mask's size field, when one element fills the register. -/
theorem size64 : ∀ imms : BitVec 6, Functions.HighestSetBit (1#1 +++ Complement.complement imms) = 6 := by
  intro imms; rw [highestSetBit]; revert imms; decide
theorem size32 : ∀ imms : BitVec 6, imms.toNat < 32 → Functions.HighestSetBit (0#1 +++ Complement.complement imms) = 5 := by
  intro imms; rw [highestSetBit]; revert imms; decide

theorem ones (n : Nat) : (Sail.BitVec.zeroExtend (Functions.Ones (n := n)) w : BitVec w) = .ofNat w (2 ^ n - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [Sail.BitVec.zeroExtend, Functions.Ones, Functions.sail_ones]

theorem once (x : BitVec w) : ((Sail.BitVec.replicateBits x 1).width! : BitVec w) = x := by
  rw [width!_eq (by omega)]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [Sail.BitVec.replicateBits, hi]

theorem low32 : ∀ x : BitVec 6, (x &&& BitVec.ofNat 6 (2 ^ 5 - 1)).toNat = x.toNat % 32 := by decide
theorem low64 : ∀ x : BitVec 6, (x &&& BitVec.ofNat 6 (2 ^ 6 - 1)).toNat = x.toNat % 64 := by decide
theorem full32 : ∀ x : BitVec 6, (x &&& BitVec.ofNat 6 (2 ^ 5 - 1) == BitVec.ofNat 6 (2 ^ 5 - 1)) =
    (x.toNat % 32 == 31) := by decide
theorem full64 : ∀ x : BitVec 6, (x &&& BitVec.ofNat 6 (2 ^ 6 - 1) == BitVec.ofNat 6 (2 ^ 6 - 1)) =
    (x.toNat % 64 == 63) := by decide
theorem wrap32 (a b : Nat) (ha : a < 32) (hb : b < 32) : (Functions.integer_subrange ((a : Int) - b) 4 0).toNat = (a + 32 - b) % 32 := by
  change (BitVec.extractLsb' 0 5 (BitVec.ofInt 6 ((a : Int) - b))).toNat = _
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, Nat.shiftRight_zero]; omega
theorem wrap64 (a b : Nat) (ha : a < 64) (hb : b < 64) : (Functions.integer_subrange ((a : Int) - b) 5 0).toNat = (a + 64 - b) % 64 := by
  change (BitVec.extractLsb' 0 6 (BitVec.ofInt 7 ((a : Int) - b))).toNat = _
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, Nat.shiftRight_zero]; omega
theorem plusOne (n : Nat) : ((n : Int) + 1).nat! = n + 1 := nat!_natCast (n + 1)

variable [Hooks] [El0]

theorem clzExec (hd : d ≤ 31) (hn : n ≤ 31) (hw : w = 32 ∨ w = 64) : Refines Eq
    (Functions.execute_aarch64_instrs_integer_arithmetic_cnt d w n .CountOp_CLZ)
    (ArmPilot.execute_aarch64_instrs_integer_arithmetic_cnt d w n .CountOp_CLZ) := by
  heads
  go
  rw [countLeadingZeros, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact X_set hd (by side)

theorem bitMasks (hw : w = 32 ∨ w = 64) : Refines Eq (Functions.DecodeBitMasks N s r b w) (ArmPilot.DecodeBitMasks N s r b w) := by
  unfold Functions.DecodeBitMasks ArmPilot.DecodeBitMasks
  rcases bits1 N with e | e <;> subst e <;> rcases hw with e | e <;> subst e
  · by_cases h : s.toNat < 32
    · have size := size32 s h
      generalize Functions.HighestSetBit _ = len at size ⊢
      subst size
      dsimp only
      closed
      simp only [low32, full32, once, ones, plusOne, ror _ _ (show 0 < 32 by decide)]
      go
      exact .pure (congrArg (fun d => (_, BitVec.ofNat 32 (2 ^ (d + 1) - 1))) (wrap32 _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))))
    · simp only [show decide (s.toNat < 32) = false by simpa using h]
      exact .rejects
  · exact .rejects
  · exact .rejects
  · have size := size64 s
    generalize Functions.HighestSetBit _ = len at size ⊢
    subst size
    dsimp only
    closed
    simp only [low64, full64, once, ones, plusOne, ror _ _ (show 0 < 64 by decide)]
    go
    exact .pure (congrArg (fun d => (_, BitVec.ofNat 64 (2 ^ (d + 1) - 1))) (wrap64 _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))))

macro_rules | `(tactic| go1) => `(tactic| first
  | (with_reducible refine Refines.bind (bitMasks (by side)) ?_; intro _ _ e; subst e)
  | fail)

theorem logicalImmExec (hd : d ≤ 31) (hn : n ≤ 31) (hw : w = 32 ∨ w = 64) : Refines Eq
    (Functions.execute_aarch64_instrs_integer_logical_immediate d w i n op f)
    (ArmPilot.execute_aarch64_instrs_integer_logical_immediate d w i n (logicalOp op) f) := by
  heads
  cases op <;> go

theorem bitfieldExec (hd : d ≤ 31) (hn : n ≤ 31) (hw : w = 32 ∨ w = 64) : Refines Eq
    (Functions.execute_aarch64_instrs_integer_bitfield d w x z n r s tm wm)
    (ArmPilot.execute_aarch64_instrs_integer_bitfield d w x z n r s tm wm) := by
  heads
  simp only [ror _ _ (show 0 < w by omega)]
  go

theorem reverseExec (hd : d ≤ 31) (hn : n ≤ 31) (hw : w = 32 ∧ (c = 16 ∨ c = 32) ∨ w = 64 ∧ (c = 16 ∨ c = 32 ∨ c = 64)) : Refines Eq
    (Functions.execute_aarch64_instrs_integer_arithmetic_rev c d w n)
    (ArmPilot.execute_aarch64_instrs_integer_arithmetic_rev c d w n) := by
  rcases hw with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ <;> (body; widths; go; unroll)
  all_goals
    closed; go
    refine X_set' hd (by simp) ?_
    joined; closed
    simp only [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange']
    bv_decide

macro_rules | `(tactic| go1) => `(tactic| (atExecutor; with_reducible first
  | exact logicalImmExec (op := .LogicalOp_AND) (by side) (by side) (by side)
  | exact logicalImmExec (op := .LogicalOp_ORR) (by side) (by side) (by side)
  | exact logicalImmExec (op := .LogicalOp_EOR) (by side) (by side) (by side)
  | exact bitfieldExec (by side) (by side) (by side)
  | exact clzExec (by side) (by side) (by side)
  | exact reverseExec (by side) (by side) (by side)
  | fail))

/-- Integer instructions with a loop. -/
def isIntegerLoop : ArmPilot.Fields → Bool
  | .andI .. | .andsI .. | .eorI .. | .orrI .. | .ubfm .. | .clz .. | .rev .. => true
  | _ => false

theorem integerLoop : ∀ f, isIntegerLoop f → Form f := by
  intro f c; cases f <;> first
    | exact absurd c Bool.false_ne_true
    | (refine Form.of rfl ?_; decoders; subst_vars; fields sf <;> closed <;> go; done)

end Trial
