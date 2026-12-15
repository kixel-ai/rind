module
public import Aeneas.Std.WP
public import Aeneas.Std.Slice
public import RindIsa.Proven
public import Lean
@[expose] public section

/-!
The generator reads a compiled assembly theorem's functional-correctness
claim and checks that the same program and precondition have a constant-time
proof and an entry-state witness. A binding identifies the call, the memory
reads it represents, and the machine conditions justified by the Rust call
and its ABI. Every condition is accounted for before emitting the wrapper's
proposition.
-/

open Lean Meta Elab Command

namespace Rind.AssemblyAxiom

/-- Substitute one typed machine observation with its Rust representation. -/
structure Read where
  α : Type
  machine : α
  expected : α
  wrapper : α

/-- One part of the entry state that the constant-time claim may treat as public. -/
structure Public where
  α : Type
  observe : α

/-- Machine conditions discharged by the ABI, along with the observations and
length conditions that tie an invocation to the wrapper's arguments. `pub`
lists, in order, the parts of the entry state the constant-time theorem's
public relation must equate, and nothing else: the wrapper's pointers, widths,
stack pointer, and static addresses, never the values behind them. -/
structure Binding where
  entry : List Prop
  frame : List Prop
  reads : List Read
  premises : List Prop
  pub : List Public

private meta def app (e : Expr) (head : Name) (arity : Nat) : MetaM (Array Expr) := do
  unless e.isAppOfArity head arity do
    throwError "expected {head}, got {e}"
  return e.getAppArgs

private meta partial def elems (l : Expr) : MetaM (List Expr) := do
  let l ← withTransparency .default <| whnf l
  if l.isAppOfArity ``List.nil 1 then
    return []
  let args ← app l ``List.cons 3
  return args[1]! :: (← elems args[2]!)

private meta partial def conjuncts (p : Expr) : MetaM (List Expr) := do
  let p := p.consumeMData
  let .const name _ := p.getAppFn | throwError "expected a pre/postcondition structure, got {p}"
  let some _ := getStructureInfo? (← getEnv) name
    | throwError "expected a pre/postcondition structure, got {p}"
  let .inductInfo info ← getConstInfo name | throwError "expected an inductive structure, got {p}"
  let [ctor] := info.ctors | throwError "expected one constructor for {p}"
  let ctorType ← instantiateForall (← getConstInfo ctor).type p.getAppArgs
  forallTelescope ctorType fun fields _ => do
    let mut leaves := []
    for field in fields do
      let prop ← inferType field
      unless ← isProp prop do
        throwError "expected a proof field, got {prop}"
      -- Keep equivalences as single conditions instead of duplicating both sides.
      if !prop.isAppOf ``Iff && (prop.getAppFn.constName?.bind (getStructureInfo? (← getEnv))).isSome then
        leaves := leaves ++ (← conjuncts prop)
      else
        leaves := leaves ++ [prop]
    return leaves

private meta def same (lhs rhs : Expr) : MetaM Bool :=
  withTransparency .all <| withNewMCtxDepth <| isDefEq lhs rhs

private meta def rewrite (reads : List (Expr × Expr)) (p : Expr) : MetaM Expr :=
  Meta.transform p (skipConstInApp := true) (pre := fun e => do
    let e := e.consumeMData
    for (machine, value) in reads do
      if e.getAppFn == machine.getAppFn && e.getAppNumArgs == machine.getAppNumArgs &&
          (← withTransparency .reducible <| withNewMCtxDepth <| isDefEq e machine) then
        return .done value
    return .continue)

/-- A machine condition may drop only when the binding accounts for its exact
proposition. Every other condition must translate without leaving machine state. -/
private meta def translate (states : Array Expr) (reads : List (Expr × Expr))
    (discharged conditions : List Expr) : MetaM (List Expr) := do
  let mut remaining := discharged
  let mut result := []
  for condition in conditions do
    let mut notDischarged := []
    let mut found := false
    for expected in remaining do
      if !found && (← same expected condition) then
        found := true
      else
        notDischarged := expected :: notDischarged
    remaining := notDischarged.reverse
    unless found do
      let translated ← rewrite reads (← zetaReduce condition)
      if states.any (fun s => translated.containsFVar s.fvarId!) then
        throwError "untranslated machine condition: {condition}"
      result := translated :: result
  unless remaining.isEmpty do
    throwError "machine conditions missing from the proof: {remaining}"
  return result.reverse

/-- The public relation a binding names: each listed observation of the entry
state `s` is equal in both states. -/
private meta def publicRelation (s : Expr) (observations : List Expr) : MetaM Expr := do
  let stateType ← inferType s
  withLocalDeclD `s₂ stateType fun s₂ => do
    let mut equalities := #[]
    for observation in observations do
      if observation.hasAnyFVar (· != s.fvarId!) then
        throwError "public observation {observation} depends on more than the entry state"
      equalities := equalities.push (← mkEq observation (observation.replaceFVar s s₂))
    let body ← match equalities.back? with
      | none => pure (mkConst ``True)
      | some last => equalities.pop.foldrM (fun p q => mkAppM ``And #[p, q]) last
    mkLambdaFVars #[s, s₂] body

private inductive Program where
  | vg (isa program : Expr)
  | ssse3

/-- Read the same registry as `rind-asm`, keyed by the callee's full Rust path. -/
private meta def registeredProgram (path : String) : MetaM Program := do
  let mut matching : List Program := []
  if ← same (mkConst ``Rind.X86_64.ChaCha20Ssse3.path) (mkStrLit path) then
    matching := [.ssse3]
  for (registry, ctor, arity, isa) in
      [(``Rind.AArch64.proven, ``Rind.AArch64.Proven.mk, 3, ``Rind.AArch64.isa),
       (``Rind.AArch64.provenBlocks, ``Prod.mk, 4, ``Rind.AArch64.isa),
       (``Rind.X86_64.proven, ``Rind.X86_64.Proven.mk, 5, ``Rind.X86_64.isa),
       (``Rind.X86_64.provenBlocks, ``Prod.mk, 4, ``Rind.X86_64.isa)] do
    for entry in ← elems (mkConst registry) do
      let fields ← app (← withTransparency .default <| whnf entry) ctor arity
      let first := if ctor == ``Prod.mk then 2 else 0
      if ← same fields[first]! (mkStrLit path) then
        matching := .vg (mkConst isa) fields[first + 1]! :: matching
  match matching with
  | [program] => return program
  | [] => throwError "no byte-checked program registered for {path}"
  | _ => throwError "multiple byte-checked programs registered for {path}"

private meta def proposition (source call : Name) (outputName : Option Name) (path : String)
    (binding : Expr) : MetaM Expr := do
  let registered ← registeredProgram path
  let .thmInfo info ← getConstInfo source | throwError "expected a checked theorem, got {source}"
  unless (← collectAxioms source).all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
    throwError "{source} has an axiom beyond Lean's standard three"
  let #[functional, supporting] ← app info.type ``And 2
    | throwError "expected a functional proof for {source}"
  unless supporting.isAppOfArity ``And 2 do
    throwError "{source} has no separate constant-time proof and entry-state witness"
  let #[constantTime, witness] ← app supporting ``And 2
    | throwError "expected a constant-time proof and entry-state witness for {source}"
  forallTelescope functional fun preArgs existsTrace => do
    let #[s, hpre] := preArgs | throwError "expected an entry state and its precondition"
    let precondition ← mkLambdaFVars #[s] (← inferType hpre)
    unless ← same witness (← mkAppM ``Exists #[precondition]) do
      throwError "{source} does not witness its functional precondition"
    let trace := (← app existsTrace ``Exists 2)[1]!
    lambdaTelescope trace fun traceArgs existsState => do
      let #[trace] := traceArgs | throwError "expected the execution trace"
      let exit := (← app existsState ``Exists 2)[1]!
      lambdaTelescope exit fun exitArgs happens => do
        let #[s'] := exitArgs | throwError "expected the exit state"
        let #[execution, post] ← app happens ``And 2 | throwError "expected execution and postcondition"
        let expected ← match registered with
          | .vg isa program => pure (mkAppN (mkConst ``VG.Exec) #[isa, program, s, trace, s'])
          | .ssse3 => do
            let start ← mkAppM ``some #[mkConst ``Rind.X86_64.ChaCha20Ssse3.Label.start]
            pure (mkAppN (mkConst ``Rind.X86_64.ChaCha20Ssse3.Run) #[start, s, trace, s'])
        unless ← same execution expected do
          throwError "{source} proves a different machine execution than the byte-checked program for {path}"
        let (ctPre, ctPub) ← match registered with
          | .vg isa program => do
            let #[ctIsa, ctPre, ctPub, ctProgram] ← app constantTime ``VG.ConstantTime 4
              | throwError "expected a constant-time proof for {source}"
            unless (← same ctIsa isa) && (← same ctProgram program) do
              throwError "{source}'s constant-time claim uses a different machine execution or precondition"
            pure (ctPre, ctPub)
          | .ssse3 => do
            let #[ctPre, ctPub] ← app constantTime ``Rind.X86_64.ChaCha20Ssse3.GraphCT 2
              | throwError "expected a graph constant-time proof for {source}"
            pure (ctPre, ctPub)
        unless ← same ctPre precondition do
          throwError "{source}'s constant-time claim uses a different machine execution or precondition"
        let pre ← conjuncts (← inferType hpre)
        let post ← conjuncts post
        forallTelescope (← getConstInfo call).type fun args result => do
          let resultType := (← app result ``Aeneas.Std.Result 1)[0]!
          let output ← match outputName with
            | some name => do
              let some arg ← args.findM? (fun arg => do return (← arg.fvarId!.getDecl).userName == name)
                | throwError "missing mutable output {name} for {source}"
              unless ← same (← inferType arg) resultType do
                throwError "mutable output {name} has a different type than the result for {source}"
              pure (some arg)
            | none => do
              unless (← same resultType (mkConst ``Aeneas.Std.U8)) ||
                  (← same resultType (mkConst ``Aeneas.Std.Usize)) do
                throwError "expected a scalar return for {source}"
              pure none
          withLocalDeclD `r resultType fun r => do
            let mapping ← withTransparency .default <| whnf
              (mkAppN binding (args ++ #[s, s', r]))
            let #[entry, frame, reads, premises, pub] ← app mapping ``Binding.mk 5
              | throwError "expected a wrapper binding"
            let observations ← (← elems pub).mapM fun observation => do
              let observation ← withTransparency .default <| whnf observation
              let #[_, value] ← app observation ``Public.mk 2 | throwError "expected a public observation"
              -- Registers come from operand records over the wrapper's
              -- arguments. Reduce them to the entry state alone.
              withTransparency .default <| Meta.reduce (← zetaReduce value)
            -- A relation that equates less, or more, than the binding's
            -- observations would weaken the constant-time claim.
            unless ← same ctPub (← publicRelation s observations) do
              throwError "{source}'s constant-time claim uses a different public relation than the binding"
            let reads ← (← elems reads).mapM fun read => do
              let read ← withTransparency .default <| whnf read
              let #[_, machine, expected, wrapper] ← app read ``Read.mk 4 | throwError "expected a read binding"
              unless ← withTransparency .all <| isDefEq machine expected do
                throwError "machine observation changed: {machine} is not {expected}"
              return ((← Core.betaReduce (← zetaReduce machine)).consumeMData, ← Core.betaReduce (← zetaReduce wrapper))
            let pre ← translate #[s, s', r] reads (← elems entry) pre
            let post ← translate #[s, s'] reads (← elems frame) post
            let premises ← elems premises
            -- Arrays carry their length in the result type.
            let slice := output.filter (fun _ => resultType.isAppOf ``Aeneas.Std.Slice)
            let post : List Expr ← if let some output := slice then do
              let length ← mkAppM ``Aeneas.Std.Slice.length #[output]
              let resultLength ← mkAppM ``Aeneas.Std.Slice.length #[r]
              pure ((← mkEq resultLength length) :: post)
            else
              pure post
            let conclusion :: rest := post.reverse
              | throwError "no result condition for {source}"
            let fullPost ← rest.foldlM (fun q p => mkAppM ``And #[p, q]) conclusion
            let fullPost ← mkLambdaFVars #[r] fullPost
            let call ← withTransparency .default <| whnf (mkAppN (mkConst call) args)
            let goal ← mkAppM ``Aeneas.Std.WP.spec #[call, fullPost]
            mkForallFVars args (← mkArrowN (premises ++ pre).toArray goal)

/-- Render the generated declaration. `admin/prove` compares its bytes with
the checked-in file after the proof build, including after a cache hit. -/
elab "#assembly_axiom" out:str imports:str declared:str path:str source:ident call:ident
    output:binderIdent binding:term : command => do
  -- A named mutable output supplies the result length. A scalar return
  -- comes directly from the block's output register.
  let outputName := match output with
    | `(binderIdent| $id:ident) => some id.getId
    | _ => none
  let type ← liftTermElabM do
    let layout ← Term.elabTerm binding none
    Term.synthesizeSyntheticMVarsNoPostponing
    proposition source.getId call.getId outputName path.getString (← instantiateMVars layout)
  unless !type.hasFVar && !type.hasMVar do
    throwError "unbound locals in generated proposition for {source}"
  let rendered ← liftTermElabM <| withOptions
    (fun o => o.setBool `pp.fullNames true |>.setBool `pp.funBinderTypes true
      |>.setBool `pp.coercions.types true |>.set `pp.width (100 : Nat)) (ppExpr type)
  -- The pretty printer may omit information that elaboration cannot recover.
  -- Check the emitted type in the same environment before writing it.
  liftTermElabM do
    let .ok parsedSyntax ← pure (Parser.runParserCategory (← getEnv) `term (toString rendered))
      | throwError "cannot parse the generated proposition for {source}"
    let parsed ← Term.elabTermEnsuringType parsedSyntax (some (.sort .zero))
    Term.synthesizeSyntheticMVarsNoPostponing
    unless ← same type (← instantiateMVars parsed) do
      throwError "the emitted proposition changed for {source}"
  liftIO <| IO.FS.writeFile out.getString (
    "module\n-- Generated by admin/prove from the Lean assembly theorem " ++ source.getId.toString ++ ".\n" ++
    "public import " ++ imports.getString ++ "\n@[expose] public section\n\n" ++
    "axiom " ++ declared.getString ++ " :\n  " ++ (toString rendered).replace "\n" "\n  " ++ "\n")

end Rind.AssemblyAxiom
