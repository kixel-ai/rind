module
public import Rind.Asm.Hoare
public import Batteries.Tactic.PermuteGoals
public meta import Lean.Elab.Tactic
public meta import Lean.Meta.Tactic.Constructor
@[expose] public section

/-! # Tactics for the triples of `Rind.Asm.Hoare` -/

/-- Evaluates `execBlock M is s = some (?u, ?tr)`. Each instruction set adds
its own rule, in `Rind.X86_64.AsmTactics` and `Rind.Aarch64.AsmRuns`. -/
syntax "asm_exec " "[" (Lean.Parser.Tactic.simpErase <|> Lean.Parser.Tactic.simpLemma),* "]" : tactic

namespace rind.asm
open Lean Meta Elab Tactic

/-- Splits a block's goal into its run and what must hold after it. The machine is
read from the goal, whose states may be written as the machine's own type. -/
elab "step_enter" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let t ← whnfR (← instantiateMVars (← g.getType))
    let .app (.app (.const ``Exists _) _) (.lam _ _ body _) := t
      | throwError "step_block: the goal is not `∃ t, … ∧ …`{indentExpr t}"
    let run := body.getArg! 0
    let isRun (e : Expr) := e.isAppOf ``VG.Exec || e.isAppOf ``Steps
    let mut run := run
    unless isRun run do run := (← unfoldDefinition? run).getD run
    unless isRun run do
      throwError "step_block: the goal does not run a block{indentExpr t}"
    let intro := if run.isAppOf ``VG.Exec then ``block else ``Steps.of
    replaceMainGoal (← g.apply (← mkAppOptM intro #[run.getArg! 0]))

end rind.asm

/-- Runs one straight-line block, leaving what must hold of the state it ends in.
The goal is `∃ t, Exec M (.block is) s tr t ∧ Q t` or `∃ t, Steps M is s t ∧ Q t`.
The lemmas given say what the block's operands and addresses are, and that its
accesses are allowed. With no list, the block runs by `rfl`. -/
syntax "step_block" (" [" (Lean.Parser.Tactic.simpErase <|> Lean.Parser.Tactic.simpLemma),* "]")? : tactic
macro_rules
  | `(tactic| step_block) => `(tactic| (
      step_enter
      on_goal 1 => rfl))
  | `(tactic| step_block [$xs,*]) => `(tactic| (
      step_enter
      on_goal 1 => asm_exec [$xs,*]))

namespace rind.asm
open Lean Meta Elab Tactic

/-- The proposition's constructor, if it is a structure or a conjunction. -/
private meta def structure? (e : Expr) : MetaM (Option (StructureInfo × Expr)) := do
  let e ← whnfCore (← instantiateMVars e)
  let .const n _ := e.getAppFn | return none
  match getStructureInfo? (← getEnv) n with
  | some i => return some (i, e)
  | none =>
    -- A definition that abbreviates a conjunction or a structure.
    let some e' ← unfoldDefinition? e | return none
    let e' ← whnfCore e'
    let .const n _ := e'.getAppFn | return none
    return (getStructureInfo? (← getEnv) n).map (·, e')

/-- The proofs of `h`'s fields, in the constructor's order. -/
private meta def fields (h : Expr) : MetaM (Option (Name × Array Expr)) := do
  let some (i, t) ← structure? (← inferType h) | return none
  let n := i.structName
  let count := (getStructureCtor (← getEnv) n).numFields
  let h ← mkExpectedTypeHint h t
  return some (n, (Array.range count).map fun k => .proj n k h)

/-- How deep structures may nest, which bounds the two recursions below. -/
private meta def depth : Nat := 64

/-- Every structure inside `h`, itself first. -/
private meta def parts : Nat → Expr → MetaM (Array Expr)
  | 0, h => return #[h]
  | n + 1, h => do
    let some (_, fs) ← fields h | return #[h]
    return #[h] ++ (← fs.flatMapM (parts n))

/-- Closes `g` from `hint`, the hypothesis' field in the same place, or else from
any of `all`. Returns the goals that are left. -/
private meta def solve (all : Array Expr) : Nat → Option Expr → MVarId → MetaM (List MVarId)
  | 0, _, g => return [g]
  | fuel + 1, hint, g => g.withContext do
    let close (h : Expr) : MetaM Bool := commitWhen do
      unless ← isDefEq (← inferType h) (← g.getType) do return false
      g.assign h
      return true
    if let some h := hint then
      if ← withReducible (close h) then return []
    match ← structure? (← g.getType) with
    | some (i, t) =>
      let n := i.structName
      let mut hints : Option (Array Expr) := none
      for h in hint.toArray ++ all do
        if let some (n', fs) ← fields h then
          -- For conjunctions the name alone does not say which one is meant.
          if n' == n ∧ (n != ``And ∨ hint == some h) then
            hints := some fs
            break
      let g ← g.change t
      let gs ← g.constructor
      let gs := gs.toArray
      let mut left := []
      for k in [0:gs.size] do
        unless ← gs[k]!.isAssigned do
          left := left ++ (← solve all fuel (hints.bind (·[k]?)) gs[k]!)
      return left
    | none =>
      if let some h := hint then
        if ← close h then return []
      for h in all do
        if ← withReducible (close h) then return []
      -- The same claim about the state now, such as an invariant of the memory.
      let head := (← g.getType).getAppFn.constName?
      if head.isSome ∧ head != some ``Eq then
        for h in all do
          if (← inferType h).getAppFn.constName? == head then
            if ← close h then return []
      if ← (try g.refl; pure true catch _ => pure false) then return []
      return [g]

/-- What a block leaves alone but its hypotheses say in other words: registers
outside the list it changes, bounds of a region written out, and a load beside
a store to a disjoint region. -/
macro "frame_leaf" : tactic => `(tactic| first
  | (intro r hr
     simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
     simp [hr]; done)
  | (with_reducible show VG.Region.Contains _ _ _
     simp [VG.Region.Contains]; done)
  | (with_reducible refine (VG.Mem.readW_writeW_sep (VG.Region.Disjoint.sep (by assumption)
       (by assumption) (by assumption)) (by decide)).trans ?_
     assumption))

/-- Runs `frame_leaf` on `g` with the facts given, undoing it unless it closes `g`. -/
private meta def tryClose (facts : Array Expr) (g : MVarId) : TacticM Bool := do
  let saved ← saveState
  try
    let g ← g.withContext do
      let hs ← facts.filterMapM fun h => do
        if h.isFVar then return none
        return some { userName := ← mkFreshUserName `h, type := ← inferType h, value := h }
      return (← g.assertHypotheses hs).2
    let gs ← withoutRecover (evalTacticAt (← `(tactic| frame_leaf)) g)
    if gs.isEmpty then return true
    saved.restore
    return false
  catch _ => saved.restore; return false

/-- Closes a goal that a block left untouched: a precondition or invariant whose
registers, stack slots and buffers read the same as in one of the hypotheses
given, or in the local context when none is. It takes structures and
conjunctions apart and closes each field by the hypothesis' own field, up to
unfolding the block's updates, by `rfl`, or by `frame_leaf`. Fields that did change
are left as goals, in order. -/
syntax (name := frameSolve) "frame_solve" (" [" term,* "]")? : tactic

@[tactic frameSolve] meta def evalFrameSolve : Tactic := fun stx => withMainContext do
  let given ← match stx with
    | `(tactic| frame_solve [$hs,*]) => hs.getElems.mapM fun h => elabTerm h none
    | _ => (← getLCtx).foldlM (init := #[]) fun hs d => do
        if d.isImplementationDetail then return hs
        if ← isProp d.type then return hs.push d.toExpr else return hs
  let all ← given.flatMapM fun h => parts depth h
  let g ← getMainGoal
  let rest ← solve all depth (if given.size == 1 then given[0]? else none) g
  let left ← rest.filterM fun l => return !(← tryClose all l)
  if left == [g] then throwError "frame_solve: no hypothesis given says this{indentExpr (← g.getType)}"
  replaceMainGoal left

end rind.asm
