module
public import Rind.SpecBoundary
public import Lean
public import Aeneas.Std.Primitives
public meta import Lean
public meta import Aeneas.Std.Primitives

open Lean Meta Elab

namespace rind.witness

/-- Shared witness for a theorem with no arguments. -/
public theorem noArguments : True := trivial

public meta section

structure WitnessMark where
  model : Option Name

deriving Inhabited

structure WitnessMarks where
  entries : List (Name × WitnessMark) := []

deriving Inhabited

private def addWitnessMarkEntry (state : WitnessMarks) (entry : Name × WitnessMark) : WitnessMarks :=
  if state.entries.any (·.1 == entry.1) then state
  else { entries := state.entries.concat entry }

private initialize witnessMarks : SimplePersistentEnvExtension (Name × WitnessMark) WitnessMarks ←
  registerSimplePersistentEnvExtension {
    addEntryFn := addWitnessMarkEntry
    addImportedFn := fun imported =>
      imported.foldl (fun state entries => entries.foldl addWitnessMarkEntry state) {}
    replay? := some <| SimplePersistentEnvExtension.replayOfFilter
      (fun state entry => !state.entries.any (·.1 == entry.1)) addWitnessMarkEntry
  }

private def addWitnessMark (decl : Name) (model : Option Name) : Command.CommandElabM Unit := do
  let info ← getConstInfo decl
  unless info matches .opaqueInfo _ do
    throwError "a witness marker requires an opaque declaration, but {decl} is not"
  let module := (← findModuleOf? decl).getD (← getMainModule)
  let module := module.toString
  unless module.endsWith ".FunsExternal" || module.endsWith ".AssemblyExternal" do
    throwError "a witness marker requires an external declaration, but {decl} is declared in {module}"
  let state := witnessMarks.getState (← getEnv)
  unless state.entries.any (·.1 == decl) do
    modifyEnv fun env => witnessMarks.addEntry env (decl, { model })

elab "rind_external " decl:term : command => do
  let decl ← Command.liftCoreM <| realizeGlobalConstNoOverloadWithInfo decl
  addWitnessMark decl none

elab "rind_dispatch_model " decl:term " := " model:term : command => do
  let decl ← Command.liftCoreM <| realizeGlobalConstNoOverloadWithInfo decl
  let model ← Command.liftCoreM <| realizeGlobalConstNoOverloadWithInfo model
  addWitnessMark decl (some model)

structure Checked where
  witnesses : NameSet := {}
  -- Contracts in one module share specifications and Rust translations.
  inspected : NameSet := {}
  deriving Inhabited

-- Export only successful checks for olean-audit. An imported module's
-- witnesses and traversal cache never discharge checks in this module.
private initialize checked : SimplePersistentEnvExtension Name Checked ←
  registerSimplePersistentEnvExtension {
    name := `rind.witness.checked
    addImportedFn := fun _ => {}
    addEntryFn := fun s thm => { s with witnesses := s.witnesses.insert thm }
  }

def hasWitness (env : Environment) (thm : Name) : Bool :=
  (checked.getState env).witnesses.contains thm

/-- Whether `c` is an axiom. Across modules an imported theorem or opaque
constant reads as an axiom too, so this asks whether `c` depends on itself,
as only an axiom does. -/
def isAxiom (c : Name) : CoreM Bool := return (← collectAxioms c).contains c

/-- Whether `c` is a theorem, also when imported from a module, where it reads
as an axiom: a proposition that is not an axiom. -/
def isTheorem (c : Name) : MetaM Bool := do
  let info ← getConstInfo c
  if info.isTheorem then return true
  return info.isAxiom && !(← isAxiom c) && (← isProp info.type)

/-- Chase aliases of contracts such as `VG.ConstantTime`. Stop at the
postcondition itself. The quantifiers implementing weakest preconditions,
absence of failure and negation are not inputs to the program. -/
partial def contractBinders (type : Expr) : MetaM Expr := do
  if type.isForall || type.isLet then return type
  if let some n := type.getAppFn.constName? then
    if [`Aeneas.Std.WP.spec, `Aeneas.Std.WP.dspec, `rind.PanicFree, `rind.Yields, ``Not, ``Ne].contains n then
      return type
  if let some body ← unfoldDefinition? type then
    return ← contractBinders body.headBeta
  return type

/-- Existentially bind every premise, including binders following a local
`let` in the theorem's statement or defined by a named contract. -/
partial def existentialTelescope (type : Expr) : MetaM Expr := do
  forallTelescope type fun args result => do
    let tail ← match ← contractBinders result with
    | .letE _ _ value body _ => existentialTelescope (body.instantiate1 value)
    | e@(.forallE ..) => existentialTelescope e
    | _ => pure (mkConst ``True)
    args.foldrM (init := tail) fun arg body => do
      mkAppM ``Exists #[← mkLambdaFVars #[arg] body]

def hypotheses (id : Syntax) : TermElabM Expr := do
  let decl ← realizeGlobalConstNoOverloadWithInfo id
  let thm ← getConstInfo decl
  unless ← isTheorem decl do throwErrorAt id "expected a theorem"
  existentialTelescope thm.type

/-- The proposition that all of this theorem's arguments have a joint instance. -/
elab "hypotheses_of% " id:ident : term => hypotheses id

/-- Only constructor patterns and the result's existentially bound fields may
select a return value. In particular a hidden empty type cannot be quantified
just to make the outside fact false. -/
partial def resultFields (e : Expr) : MetaM (Array Expr) := do
  let e ← whnf e
  if e.isFVar then return #[e]
  let some ctor := e.getAppFn.constName? | throwError "expected a return constructor at {e}"
  let .ctorInfo info ← getConstInfo ctor | throwError "expected a return constructor at {e}"
  let args := e.getAppArgs
  unless args.size == info.numParams + info.numFields do throwError "unsaturated constructor {e}"
  return (← (args.extract info.numParams args.size).mapM resultFields).flatten

/-- Unfold wrappers to check the actual calls, successful return
patterns, and connectives. Each existential belongs to a single return. -/
partial def outsideFact (p : Expr) (vars : Array Expr := #[]) : MetaM Unit := do
  let e ← whnf p
  let fn := e.getAppFn
  let args := e.getAppArgs
  if e.isAppOfArity ``Exists 2 then
    let pred := args[1]!
    let name := if pred.isLambda then pred.bindingName! else `result
    withLocalDeclD name args[0]! fun x => do
      outsideFact (pred.beta #[x]) (vars.push x)
  else if vars.isEmpty && (fn.isConstOf ``And || fn.isConstOf ``Or) then
    outsideFact args[0]!
    outsideFact args[1]!
  else
    let_expr Eq _ lhs rhs := e | throwError "expected an outside return fact at {e}"
    let some call := lhs.getAppFn.constName? | throwError "expected an opaque external check at {lhs}"
    if lhs.hasFVar then throwError "expected closed inputs at {lhs}"
    let marks := witnessMarks.getState (← getEnv)
    let mark := marks.entries.find? (·.1 == call) |>.map (·.2)
    let external := mark.any (·.model.isNone)
    let model := mark.bind WitnessMark.model
    unless external || model.isSome do
      throwError "{call} is not marked by a witness command, so no witness may assume what it returns"
    -- Witness commands mark opaque declarations only. One reads as an axiom
    -- unless the witness file imports its module with `import all`.
    unless (← getConstInfo call) matches .opaqueInfo _ do
      let some mod ← findModuleOf? call | throwError "unknown module for {call}"
      throwError "import all {mod} so {call} retains its opaque definition"
    if vars.isEmpty then
      if lhs.isConst && model.any rhs.getAppFn.isConstOf then return
      -- Allocation success and refusal are both observable outside choices.
      if external && (rhs.isConstOf ``true || rhs.isConstOf ``false) then return
    unless external do throwError "expected {call} to equal its model at {e}"
    let_expr Aeneas.Std.Result.ok _ result := rhs | throwError "expected a successful return at {rhs}"
    let fields ← resultFields result
    unless fields.size == vars.size && vars.all fields.contains do
      throwError "expected a return pattern binding exactly its existential fields at {e}"

declare_syntax_cat witness_axioms
syntax " with " "[" ident,* "]" : witness_axioms

/-- Check a named proof against the pinned theorem's actual binders. Any axiom
beyond the theorem's dependencies and Lean's logic must be listed explicitly. -/
elab "#check_witness " id:ident " using " proofId:ident extras:(witness_axioms)? :
    command => Command.liftTermElabM do
  let goal ← hypotheses id
  let thm ← realizeGlobalConstNoOverloadWithInfo id
  let proof ← realizeGlobalConstNoOverloadWithInfo proofId
  let decl ← getConstInfo proof
  unless ← isTheorem proof do throwErrorAt proofId "expected a witness theorem"
  forallTelescope decl.type fun args result => do
    unless ← isDefEq result goal do throwErrorAt proofId "witness does not establish the hypotheses of {thm}"
    for arg in args do
      let ty ← inferType arg
      unless ← isProp ty do throwErrorAt proofId "witness takes a data argument of type {ty}"
      outsideFact ty
  let allowed := (← collectAxioms thm) ++ #[``propext, ``Classical.choice, ``Quot.sound]
  let extra := (← collectAxioms proof).filter (!allowed.contains ·)
  let pinned ← match extras with
    | some stx =>
      let `(witness_axioms| with [$ids:ident,*]) := stx | throwUnsupportedSyntax
      ids.getElems.mapM fun id => do
        let name ← realizeGlobalConstNoOverloadWithInfo id
        pure name
    | none => pure #[]
  for ax in extra do
    unless pinned.contains ax do throwErrorAt proofId "witness adds axiom {ax}"
  for ax in pinned do
    unless extra.contains ax do throwErrorAt proofId "witness has no additional dependency on {ax}"
  unless pinned.size == extra.size do throwErrorAt proofId "duplicate witness axiom pin"
  let state := checked.getState (← getEnv)
  let inspected ← checkSpecBoundary thm state.inspected
  modifyEnv fun env => checked.addEntry (checked.setState env { state with inspected }) thm

end

end rind.witness
