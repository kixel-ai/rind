module
public meta import Lean.Meta.Tactic.Rename
public import Trial.Form
public import Trial.Lanes
@[expose] public section

/-! Vector instructions: `go` with rules for the vector registers and for loops over elements. -/

namespace Trial
open Armv9 Register
set_option autoImplicit true

/-! ## Widths -/

section
open Lean Meta Elab Tactic

/-- The natural number a sum or product of casts and literals is the cast of. -/
meta def asNat : Expr → Option Expr
  | .mdata _ e => asNat e
  | .app (.app (.app (.const ``Nat.cast _) _) _) n | .app (.const ``Int.ofNat _) n => some n
  | .app (.app (.app (.const ``OfNat.ofNat _) _) n) _ => n.rawNatLit?.map mkNatLit
  | .app (.app (.app (.app (.app (.app (.const ``HAdd.hAdd _) _) _) _) _) a) b => return mkNatAdd (← asNat a) (← asNat b)
  | .app (.app (.app (.app (.app (.app (.const ``HMul.hMul _) _) _) _) _) a) b => return mkNatMul (← asNat a) (← asNat b)
  | _ => none

/-- Write `(n : Int).nat!` as `n` and work out numbers without variables, inside the types and
instances of the goal too, where `simp` does not look. The new goal is the old one by definition. -/
scoped elab "widths" : tactic => liftMetaTactic1 fun g => do
  let t ← transform (← instantiateMVars (← g.getType)) (post := fun e => do
    let e := match_expr e with
      | Int.nat! i => (asNat i).getD e
      | _ => e
    let op := e.getAppFn.constName?.getD .anonymous
    unless [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.div].contains op do return .done e
    if e.hasFVar || e.hasMVar || e.hasLooseBVars then return .done e
    unless ← isDefEq (← inferType e) (mkConst ``Nat) do return .done e
    match ← whnfD e with
    | .lit (.natVal n) => return .done (mkNatLit n)
    | _ => return .done e)
  g.replaceTargetDefEq t

/-- A closed number or truth value, worked out. -/
meta def closedNumber? (e : Expr) : MetaM (Option Expr) := do
  match_expr ← inferType e with
  | Nat => if e.isRawNatLit || e.nat?.isSome then return none
           let .lit (.natVal n) ← whnfD e | return none
           return mkNatLit n
  | Int => if e.int?.isSome then return none
           match_expr ← whnfD e with
           | Int.ofNat n => let .lit (.natVal n) ← whnfD n | return none
                            return some (toExpr (n : Int))
           | Int.negSucc n => let .lit (.natVal n) ← whnfD n | return none
                              return some (toExpr (Int.negSucc n))
           | _ => return none
  | Bool => match_expr ← whnfD e with
            | true => return some (mkConst ``true)
            | false => return some (mkConst ``false)
            | _ => return none
  | _ => return none

/-- The same, or a loop's list of indices. -/
meta def closedValue? (e : Expr) : MetaM (Option Expr) := do
  if e.hasFVar || e.hasMVar || e.hasLooseBVars || !e.isApp then return none
  let .app (.const ``List _) α ← inferType e | closedNumber? e
  if e.isAppOf ``List.cons then return none
  let mut (items, rest) := (#[], e)
  repeat
    match_expr ← whnfD rest with
    | List.cons _ x xs => items := items.push ((← closedNumber? x).getD x); rest := xs
    | List.nil _ => return some (← mkListLit α items.toList)
    | _ => break
  return none

/-- Work out every closed number and truth value of the goal: what a decoder says of its sizes, once
the fields they depend on are known. -/
scoped elab "closed" : tactic => liftMetaTactic1 fun g => do
  let t ← transform (← instantiateMVars (← g.getType)) (pre := fun e => do
    if let some v ← closedValue? e then return .done v
    return .continue)
  g.replaceTargetDefEq t
end

/-! ## Elements, at an index and a size written the way Sail's text does -/

theorem elem_read' [Hooks] {N size : Nat} (v : BitVec N) (e : Int) (h0 : 0 ≤ e) (h : (e.toNat + 1) * size ≤ N) (pos : 0 < size) :
    Functions.Elem_read v e size = (Pure.pure (v.extractLsb' (e.toNat * size) size) : Armv9.SailM _) := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  exact elem_read v n size h pos

theorem elem_set' [Hooks] {N size : Nat} (v : BitVec N) (e : Int) (x : BitVec size) (h0 : 0 ≤ e) (h : (e.toNat + 1) * size ≤ N) (pos : 0 < size) :
    Functions.Elem_set v e size x = (Pure.pure (Sail.BitVec.updateSubrange' v (e.toNat * size) size x) : Armv9.SailM _) := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  exact elem_set v n size x h pos

attribute [sail] Int.toNat_natCast Functions.Ones Functions.sail_ones
@[sail] theorem toNat_twice (i p : Nat) : ((2 : Int) * i + p).toNat = 2 * i + p := by omega
@[sail] theorem toNat_twice0 (i : Nat) : ((2 : Int) * i + 0).toNat = 2 * i := by omega
@[sail] theorem toNat_twice1 (i : Nat) : ((2 : Int) * i + 1).toNat = 2 * i + 1 := by omega

/-- `a` elements of the `k` that fill a vector fit it. -/
theorem fits {a k w D : Nat} (all : k * w = D) (h : a ≤ k) : a * w ≤ D := all ▸ Nat.mul_le_mul_right w h
theorem fits2 {a k w D : Nat} (all : k * w = D) (h : a ≤ k) : a * (2 * w) ≤ 2 * D := by
  rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left 2 (fits all h)
theorem all2 {k w D : Nat} (all : k * w = D) : k * (2 * w) = 2 * D := by rw [Nat.mul_left_comm, all]
theorem fits64 {a k w : Nat} (all : k * w = 64) (h : a ≤ k) : a * (2 * w) ≤ 128 := fits2 all h
theorem all64 {k w : Nat} (all : k * w = 64) : k * (2 * w) = 128 := all2 all

@[sail] theorem nat!_litMul (a n : Nat) : ((no_index (OfNat.ofNat n) : Int) * (a : Int)).nat! = OfNat.ofNat n * a := rfl
@[sail] theorem integerLow2 (i : Int) : ((Functions.integer_subrange i ((2 : Int) * w - 1) 0).width! : BitVec (2 * w)) = .ofInt (2 * w) i :=
  integerLow (w := 2 * w) i
theorem ofInt_mul (a b : Nat) : BitVec.ofInt w ((a : Int) * b) = BitVec.ofNat w (a * b) := by
  rw [← Int.natCast_mul, BitVec.ofInt_natCast]

theorem ofInt_min (a b : BitVec w) : BitVec.ofInt w (min (a.toNat : Int) b.toNat) = if a.toNat ≤ b.toNat then a else b := by
  split
  · rw [Int.min_eq_left (by omega), BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [Int.min_eq_right (by omega), BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
@[sail] theorem not_zero : ~~~(0#w) = BitVec.allOnes w := BitVec.not_zero
@[sail] theorem ge_cast (a b : Nat) : decide ((a : Int) ≥ b) = decide (a ≥ b) := decide_eq_decide.mpr Int.ofNat_le
@[sail] theorem gt_cast (a b : Nat) : decide ((a : Int) > b) = decide (a > b) := decide_eq_decide.mpr Int.ofNat_lt
theorem beq_ite (a b : BitVec w) (x y : γ) : (if a = b then x else y) = if (a == b) = true then x else y := by simp

/-- An unsigned or signed reading. -/
theorem aslInt [Hooks] {x : BitVec w} (h : 0 < w) : Functions.asl_Int x u = (Pure.pure (if u then (x.toNat : Int) else x.toInt) : Armv9.SailM _) := by
  cases u <;> simp [Functions.asl_Int, assert_pure, Sail.BitVec.length, h]

theorem toNat_product (a b c : Nat) : ((a : Int) * b + c).toNat = a * b + c := rfl
attribute [sail] toNat_product

theorem replace (x : BitVec 128) (lo : Nat) (y : BitVec w) : Sail.BitVec.updateSubrange' x lo w y = ArmPilot.replaceBits x lo y := by
  simp only [Sail.BitVec.updateSubrange', ArmPilot.replaceBits, BitVec.and_comm, BitVec.zeroExtend_eq_setWidth]

theorem rshr [Hooks] (i : Int) (c : Nat) (r : Bool) (h : 0 < c) :
    Functions.RShr i c r = (Pure.pure (if r then (i + 2 ^ (c - 1)) / 2 ^ c else i / 2 ^ c) : Armv9.SailM _) := by
  have e : ((c : Int) - 1) = ((c - 1 : Nat) : Int) := by omega
  unfold Functions.RShr
  dsimp only
  rw [assert_pure (by simpa using h), pure_bind, e]
  cases r <;> simp [Sail.Int.shiftl, Sail.Int.shiftr]
theorem ofInt_shr (x : BitVec w) (c : Nat) : BitVec.ofInt w ((x.toNat : Int) / 2 ^ c) = x >>> c := by
  rw [show ((x.toNat : Int) / 2 ^ c) = ((x.toNat / 2 ^ c : Nat) : Int) by rw [Int.natCast_ediv, Int.natCast_pow]; rfl, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp [Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)]
theorem ofInt_sshr (x : BitVec w) (c : Nat) : BitVec.ofInt w (x.toInt / 2 ^ c) = x.sshiftRight c := by
  show _ = BitVec.ofInt w (x.toInt >>> c)
  rw [Int.shiftRight_eq_div_pow, Int.natCast_pow]; rfl
@[sail] theorem zero_element (lo : Nat) : (0#D).extractLsb' lo w = 0#w := by simp

/-- Sail marks the upper of two joined vectors. -/
theorem elem_joined [Hooks] {x : BitVec v} {y : BitVec D} (h : v = u) :
    Functions.Elem_read ((x.width! : BitVec u) ++ y) e w = Functions.Elem_read (x ++ y) e w := by subst h; rw [width!_self]

/-- A loop, as one over the list of its indices. -/
theorem range_list [Monad m] (r : Sail.IntRange) (s : β) (f : Int → β → m (ForInStep β)) : forIn r s f = forIn r.values s f := rfl

/-- Go through a loop of known length step by step. -/
scoped macro "unroll" : tactic => `(tactic| (
  simp only [range_list]; closed
  simp (disch := decide) only [List.forIn_cons, List.forIn_nil, elem_read', elem_set', aslInt, pure_bind, bind_assoc]))

/-- Lanes of literal count and size, as one joined vector. -/
scoped macro "joined" : tactic => `(tactic| (simp only [ArmPilot.lanes]; widths; simp only [BitVec.cast_eq]))

/-- An index and a size within a vector. -/
scoped macro "fit" : tactic => `(tactic| first
  | assumption
  | omega
  | (simp only [Int.toNat_natCast, toNat_twice, toNat_twice0, toNat_twice1, toNat_product]; first | assumption | exact fits ‹_› (by omega) | exact fits2 ‹_› (by omega) | exact fits64 ‹_› (by omega))
  | (simp; done)
  | (simp; omega)
  | fail)

/-- An equation between elements. -/
scoped macro "element" : tactic => `(tactic| first
  | rfl
  | (simp (disch := first | omega | width) only [sail, ofInt_mul, ofInt_min, ofInt_shr, ofInt_sshr, beq_ite, *]; done)
  | (simp (disch := first | omega | width) only [sail, ofInt_mul, ofInt_min, ofInt_shr, ofInt_sshr, beq_ite, *]; rfl)
  | (split <;> simp_all [sail]; done)
  | fail)

section
variable [Hooks]

variable [Cpu]
theorem Puts.pure {old : BitVec D} {s : β} {result : β → BitVec D} {lo lo' w : Nat} {x x' : BitVec w}
    (r : result s = Sail.BitVec.updateSubrange' old lo' w x') (l : lo' = lo) (h : x' = x) :
    Puts (Pure.pure (.yield s)) result old lo w x := by
  subst l h; refine Refines.pure ?_; exact ⟨s, rfl, r⟩

end

section
variable [Hooks] [El0]

/-- Sail's loop over the elements of a result, which it then writes, is the slice's `lanes`. -/
theorem V_setLanes {f : Int → β → Armv9.SailM (ForInStep β)} {k w D r : Nat} {K : Int} {g : Nat → BitVec w} {result : β → BitVec D} {s : β}
    (hr : r ≤ 31) (hD : D ∈ [8, 16, 32, 64, 128]) (all : k * w = D) (pos : 0 < k) (hK : K = k)
    (body : ∀ i : Nat, i < k → ∀ s, Puts (f i s) result (result s) (i * w) w (g i)) :
    Refines Eq (forIn ({ start := 0, stop := K - 1, step := 1, step_pos := ne } : Sail.IntRange) s f >>= fun s => Functions.V_set r D (result s))
      (ArmPilot.V_set r D ((ArmPilot.lanes g (k - 1)).setWidth D)) := by
  rw [loop _ k (by omega)]
  exact Refines.lanes g result all pos body fun s h => V_set' hr hD h

/-- The same for two neighbouring elements in each step. -/
theorem V_setPairs {f : Int → β → Armv9.SailM (ForInStep β)} {k w D r : Nat} {K : Int} {g : Nat → BitVec (w + w)} {result : β → BitVec D} {s : β}
    (hr : r ≤ 31) (hD : D ∈ [8, 16, 32, 64, 128]) (all : k * (w + w) = D) (pos : 0 < k) (hK : K = k)
    (body : ∀ i : Nat, i < k → ∀ s, Puts (f i s) result (result s) (i * (w + w)) (w + w) (g i)) :
    Refines Eq (forIn ({ start := 0, stop := K - 1, step := 1, step_pos := ne } : Sail.IntRange) s f >>= fun s => Functions.V_set r D (result s))
      (ArmPilot.V_set r D ((ArmPilot.lanes g (k - 1)).setWidth D)) := V_setLanes hr hD all pos hK body

/-- One element, read before the loop. -/
theorem Refines.element {f : BitVec w → Armv9.SailM α} {R : α → β → Prop} {v : BitVec D} {e : Int} (h0 : 0 ≤ e) (h : (e.toNat + 1) * w ≤ D)
    (pos : 0 < w) (k : Refines R (f (v.extractLsb' (e.toNat * w) w)) q) : Refines R (Functions.Elem_read v e w >>= f) q := by
  rw [elem_read' v e h0 h pos, pure_bind]; exact k

/-- One element, written outside a loop. -/
theorem Refines.setElement {f : BitVec D → Armv9.SailM α} {R : α → β → Prop} {v : BitVec D} {e : Int} {x : BitVec w} (h0 : 0 ≤ e)
    (h : (e.toNat + 1) * w ≤ D) (pos : 0 < w) (k : Refines R (f (Sail.BitVec.updateSubrange' v (e.toNat * w) w x)) q) :
    Refines R (Functions.Elem_set v e w x >>= f) q := by
  rw [elem_set' v e x h0 h pos, pure_bind]; exact k

theorem rol {x y : BitVec w} (h : x = y) (pos : 0 < w) (k : Nat) : Refines Eq (Functions.ROL x k) (ArmPilot.ROL y k) := by
  subst h
  by_cases hk : k ≤ w
  · have e : ((w : Int) - k).nat! = w - k := by rw [nat!_eq (by omega)]; omega
    simp only [Functions.ROL, ArmPilot.ROL, Sail.BitVec.length, e, ror _ _ pos]
    rw [assert_pure (by simpa using hk), pure_bind, ite_eq_right (c := k > w) (by omega)]
    cases k <;> exact .pure rfl
  · simp only [ArmPilot.ROL]
    rw [ite_eq_left (c := k > w) (by omega)]; exact .rejects

/-- The upper or lower half of a register. -/
theorem Vpart_read (hn : n ≤ 31) (hp : p = 0 ∨ p = 1) :
    Refines Eq (Functions.Vpart_read (n : Nat) (p : Nat) 64) (ArmPilot.Vpart_read n p 64) := by
  unfold Functions.Vpart_read ArmPilot.Vpart_read
  rcases hp with rfl | rfl
  · refine Refines.assert (by simp; omega) (Refines.assert rfl ?_)
    exact Refines.assert rfl (Refines.assert rfl (V_read hn (by simp)))
  · refine Refines.assert (by simp; omega) (Refines.assert rfl (Refines.assert rfl ?_))
    refine Refines.bind (V_read hn (by simp)) ?_; intro _ _ e; subst e
    exact .pure (subrange _ rfl)
end

/-- One step of a loop over elements, once every `if` in it is settled. -/
scoped macro "step" : tactic => `(tactic| (
  simp (disch := fit) only [sail, elem_joined, elem_read', elem_set', aslInt, assert_pure, shl_int, shr_int, rshr, BitVec.zero_add, pure_bind, bind_assoc, Bool.false_eq_true, ite_true, ite_false, reduceIte, Bool.not_true, Bool.not_false];
  refine Puts.pure rfl (by first | rfl | (simp only [Int.toNat_natCast, toNat_twice, toNat_twice0, toNat_twice1, toNat_product]; done)) ?_;
  try element))

/-- An equation between whole vectors. -/
scoped macro "whole" : tactic => `(tactic| first
  | rfl
  | (simp (disch := first | omega | width) only [sail, replace, ror]; done)
  | (simp (disch := first | omega | width) only [sail, replace, ror]; rfl)
  | (simp (disch := first | omega | width) [sail, replace, ror]; done)
  | (simp (disch := first | omega | width) [sail, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange'] <;> bv_decide)
  | fail)

/-- A vector's width. -/
scoped macro "vwidth" : tactic => `(tactic| first | assumption | (simp; done) | (simp at *; omega) | fail)

macro_rules | `(tactic| go1) => `(tactic| first
  | (with_reducible refine Refines.bind (V_read (by side) (by vwidth)) ?_; intro _ _ e; subst e)
  | (with_reducible refine Refines.bind (Vpart_read (by side) (by side)) ?_; intro _ _ e; subst e)
  | (with_reducible refine Refines.element (by fit) (by fit) (by fit) ?_)
  | (with_reducible refine Refines.setElement (by fit) (by fit) (by fit) ?_)
  | (with_reducible refine Refines.bind (rol (by whole) (by omega) _) ?_; intro _ _ e; subst e)
  | with_reducible exact V_set' (by side) (by vwidth) (by whole)
  | ((with_reducible refine V_setLanes (by side) (by vwidth) (by assumption) (by assumption) rfl ?_); intro _ _ _; step)
  | ((with_reducible refine V_setLanes (by side) (by vwidth) (all2 (by assumption)) (by assumption) rfl ?_); intro _ _ _; step)
  | ((with_reducible refine V_setLanes (by side) (by vwidth) (all64 (by assumption)) (by assumption) rfl ?_); intro _ _ _; step)
  | fail)
/-- One question about the machine. -/
scoped macro "machine" : tactic => `(tactic| with_reducible first
  | (refine Refines.skip FPEnabled64 fun _ _ => ?_)
  | (refine Refines.skip (HaveSHA1Ext (by assumption)) ?_; intro _ e; subst e)
  | (refine Refines.skip (HaveSHA256Ext (by assumption)) ?_; intro _ e; subst e)
  | (refine Refines.skip (HaveSHA512Ext (by assumption)) ?_; intro _ e; subst e)
  | (refine Refines.skip (HaveSHA3Ext (by assumption)) ?_; intro _ e; subst e)
  | (refine Refines.skip (HaveAESExt (by assumption)) ?_; intro _ e; subst e)
  | (refine Refines.skip (HaveBit128PMULLExt (‹∀ g, needs _ = some g → Cpu.has g› _ rfl)) ?_; intro _ e; subst e)
  | (refine Refines.skip (anyFeature .FEAT_PMULL) fun _ _ => ?_)
  | (refine Refines.skip UsingAArch32 ?_; intro _ e; subst e)
  | fail)
macro_rules | `(tactic| go1) => `(tactic| machine)

/-- What the executors of vectors with elements assume of their sizes. -/
structure Shape (D w k : Nat) : Prop where
  all : k * w = D
  pos : 0 < k
  size : 0 < w
  width : D ∈ [8, 16, 32, 64, 128]

/-- Unfold an executor or a decoder. -/
scoped macro "body" : tactic => `(tactic| (heads; try dsimp only [Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.length, Sail.BitVec.slice]))
/-- The same for an executor, and name what its shape says. -/
scoped macro "shape " h:ident : tactic => `(tactic| (body; widths; obtain ⟨_, _, _, _⟩ := $h))

/-! ## Forms -/

theorem bits5 : ∀ x : BitVec 5, x = 0#5 ∨ x = 1#5 ∨ x = 2#5 ∨ x = 3#5 ∨ x = 4#5 ∨ x = 5#5 ∨ x = 6#5 ∨ x = 7#5 ∨
    x = 8#5 ∨ x = 9#5 ∨ x = 10#5 ∨ x = 11#5 ∨ x = 12#5 ∨ x = 13#5 ∨ x = 14#5 ∨ x = 15#5 ∨
    x = 16#5 ∨ x = 17#5 ∨ x = 18#5 ∨ x = 19#5 ∨ x = 20#5 ∨ x = 21#5 ∨ x = 22#5 ∨ x = 23#5 ∨
    x = 24#5 ∨ x = 25#5 ∨ x = 26#5 ∨ x = 27#5 ∨ x = 28#5 ∨ x = 29#5 ∨ x = 30#5 ∨ x = 31#5 := by decide

section
open Lean Meta Elab Tactic
/-- Split on every value of the named fields of a form. -/
scoped elab "fields" ids:(ppSpace ident)* : tactic => do
  for id in ids do
    let goals ← (← getGoals).mapM fun g => do
      let some d := (← g.getDecl).lctx.findDeclRevM? (m := Id) fun d => if d.userName.eraseMacroScopes == id.getId then some d else none
        | throwError "no field {id}"
      setGoals [← g.rename d.fvarId id.getId]
      let x := mkIdent id.getId
      let some w := d.type.getAppArgs[0]?.bind (·.nat?) | throwError "not a field: {id}"
      match w with
      | 1 => evalTactic (← `(tactic| rcases bits1 $x with h | h <;> subst h))
      | 2 => evalTactic (← `(tactic| rcases bits2 $x with h | h | h | h <;> subst h))
      | 3 => evalTactic (← `(tactic| rcases bits3 $x with h | h | h | h | h | h | h | h <;> subst h))
      | 4 => evalTactic (← `(tactic| rcases bits4 $x with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h))
      | 5 => evalTactic (← `(tactic| rcases bits5 $x with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h))
      | _ => throwError "too many values: {id}"
      getGoals
    setGoals goals.flatten

/-- Apply the theorem of the list that is about the executor in the goal. The arguments are matched
one at a time, the slice's natural numbers before Sail's integers. -/
scoped elab "executor" "[" ids:ident,* "]" : tactic => liftMetaTactic fun g => do
  let target ← instantiateMVars (← g.getType)
  let programs (t : Expr) := (t.getAppArgs[t.getAppNumArgs - 2]!, t.getAppArgs[t.getAppNumArgs - 1]!)
  let (p, q) := programs target
  for id in ids.getElems do
    let e ← mkConstWithFreshMVarLevels (← realizeGlobalConstNoOverload id)
    let goals ← observing? do
      let (args, kinds, type) ← forallMetaTelescope (← inferType e)
      let (p', q') := programs type
      guard (p'.getAppFn.constName? == p.getAppFn.constName?)
      for m in args, k in kinds do
        if k.isInstImplicit then discard <| isDefEq m (← synthInstance (← inferType m))
      let mut late := #[]
      for (x', x) in (q'.getAppArgs.zip q.getAppArgs) ++ p'.getAppArgs.zip p.getAppArgs do
        unless ← isDefEq x' x do late := late.push (x', x)
      for (x', x) in late do guard (← isDefEq (← instantiateMVars x') x)
      g.assign (mkAppN e args)
      args.toList.filterMapM fun m => return if ← m.mvarId!.isAssigned then none else some m.mvarId!
    if let some goals := goals then return goals
  throwError "no theorem about {p}"
end

theorem below (x : BitVec 5) : x.toNat ≤ 31 := by omega
/-- What an executor's theorem asks of the literals a decoder gives it. -/
scoped macro "sizes" : tactic => `(tactic| first
  | omega
  | exact below _
  | exact Shape.mk (by decide) (by decide) (by decide) (by decide)
  | decide
  | rfl
  | simp
  | fail)
section
variable [Hooks] [Cpu]
theorem undefinedRange : Reports (undefined_range a b) fun _ => True := Refines.skip (choose .int) fun _ _ => Refines.pure (by trivial)
theorem undefinedIndex : Reports (EStateM.nat! (undefined_range a b)) fun _ => True :=
  Refines.skip undefinedRange fun _ _ => Refines.pure (by trivial)
end

/-- A form whose decoders check and compute sizes from the fields the first tactic splits on, by its
executor's theorem. -/
scoped macro "form " s:tacticSeq " by " "[" ids:ident,* "]" : tactic => `(tactic| (
  refine Form.of rfl ?_; decoders; subst_vars
  ($s) <;> closed <;> tidy
  repeat' first
    | with_reducible exact Refines.reject
    | with_reducible exact Refines.rejects
    | (with_reducible refine Refines.skip undefinedIndex fun _ _ => ?_)
    | (with_reducible refine Refines.skip undefinedBits fun _ _ => ?_)
    | (with_reducible refine Refines.assert (by side) ?_)
    | (with_reducible refine Refines.skip pick fun _ _ => ?_)
    | exact absurd ‹_ = _› (by decide)
    | (machine <;> tidy)
    | (executor [$ids,*] <;> sizes)
    | (split <;> tidy)))

end Trial
