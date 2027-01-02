import Lean
import Lean.Meta.Tactic.BVDecide.Reflect.Basic
import Std.Tactic.BVDecide

/-!
Finds the `bv_decide` certificate axioms of Lean modules and writes, for each,
the CNF its certificate refutes and the certificate, for `admin/check-bv-lrat`,
which checks each pair with cake_lpr.

- `--scan (<module> | @<file of modules>)...` reads each module's compiled
  declarations without importing it, as `admin/kernel-replay.lean` does, and
  prints `<module>\t<count>` for each module that declares certificate axioms.
  It fails on any axiom whose name or statement mentions `bv_decide`'s checker
  but is not exactly a certificate axiom, so none goes unchecked.
- `--extract=<dir> (<module> | @<file of modules>)...` imports the modules
  together, which must be able to share an environment, and, for the `n`th
  certificate axiom of each `verifyBVExpr exprDef certDef = true`, reads both definitions as the
  kernel has them, checks that Lean's own checker accepts the pair, as the axiom
  says, and writes `<dir>/<module>/<n>.cnf`, the CNF `verifyBVExpr` checks the
  certificate against, as DIMACS; `<n>.lrat` beside it, the certificate as
  textual LRAT, which cake_lpr reads; and `<n>.name`, the axiom's name.

Soundness boundary. Lean proves in its kernel that `verifyBVExpr bv cert =
true` makes `bv` unsatisfiable (`unsat_of_verifyBVExpr_eq_true`), through the
verified bit-blaster and Tseitin encoding, if the CNF `cnfOf bv` below is
unsatisfiable. cake_lpr checks that last fact, so Lean's compiled LRAT checker
drops out of what a proof's meaning trusts.

No code of the module runs. It need not match the definitions: a metaprogram can
attach another definition's, leaving nothing `admin/olean-audit.lean` looks for,
or code that forges this file's output. So the certificate is read off its
string literal, and the formula's term is compiled again over Lean's own library
alone, which refuses one that names anything else. The kernel must then find
`exprDef` equal to the value that gave, quoted as plain data, which refuses one
that rests on an `opaque` constant such as `System.Platform.numBits`, whose value
on this host the kernel does not know.

What stays trusted is the toolchain's own compiled code: `cnfOf`, which must
compute what the kernel's definition does, the quoting (`ToExpr`), and the DIMACS
printer, `CNF.dimacs`. The axiom's literal claim, that Lean's checker returns
`true`, is only as good as its compiled code, which runs here again; a proof that
used the axiom otherwise than through `unsat_of_verifyBVExpr_eq_true` would rest
on it.
-/

open Lean Std.Sat Std.Tactic.BVDecide Lean.Meta.Tactic.BVDecide

/-! Every name below that Lean's `bv_decide` defines comes from Lean v4.36.0,
which `proofs/lean-toolchain` pins. The `rfl` theorem fails this file's build
when `verifyBVExpr` derives its CNF another way, so a toolchain bump cannot
make this check another formula than the one the axiom is about. -/

/-- The CNF `verifyBVExpr` checks a certificate against. -/
def cnfOf (bv : BVLogicalExpr) : CNF Nat :=
  AIG.toCNF bv.bitblast.relabelNat

theorem verifyBVExpr_checks_cnfOf :
    Reflect.verifyBVExpr = fun bv cert => Reflect.verifyCert (cnfOf bv) cert :=
  rfl

/-- The declarations of `module`'s most private part, which holds every
declaration of the others, read without importing it. -/
unsafe def readModule (module : Name) : IO (Array (Name × ConstantInfo)) := do
  let mFile ← findOLean module
  unless (← mFile.pathExists) do
    throw <| IO.userError s!"check-bv-lrat: {module} has no .olean at {mFile}"
  let mut fnames := #[mFile]
  let sFile := OLeanLevel.server.adjustFileName mFile
  if (← sFile.pathExists) then
    fnames := fnames.push sFile
    let pFile := OLeanLevel.private.adjustFileName mFile
    if (← pFile.pathExists) then
      fnames := fnames.push pFile
  let parts ← readModuleDataParts fnames
  let some (first, _) := parts[0]? | throw <| IO.userError s!"check-bv-lrat: cannot read {module}"
  if first.isModule && parts.size != 3 then
    throw <| IO.userError s!"check-bv-lrat: {module} has no .olean.private beside {mFile}"
  let some (last, _) := (if first.isModule then parts.back? else parts[0]?) | unreachable!
  return last.constNames.zip last.constants

/-- Certificate markers in the name itself, as `admin/kernel-replay.lean`
counts them. -/
def bvMarkers : Name → Nat
  | .anonymous => 0
  | .num p _ => bvMarkers p
  | .str p s =>
    let count := bvMarkers p
    match p with
    | .str (.str root "_native") "bv_decide" =>
      if !root.isAnonymous && s.startsWith "ax_" && s.toList.all isIdRest then count + 1 else count
    | _ => count

/-- The expression and certificate definitions of a certificate axiom, which
has the shape `admin/kernel-replay.lean`'s `isBvAxiom` admits. -/
def certificate? (info : AxiomVal) : Option (Name × Name) := do
  guard (bvMarkers info.name == 1)
  guard ((info.name.toString.splitOn "._native.bv_decide.ax_").length == 2)
  guard info.levelParams.isEmpty
  let .app (.app (.app (.const ``Eq [.succ .zero]) (.const ``Bool [])) lhs)
      (.const ``Bool.true []) := info.type | none
  let .app (.app (.const ``Reflect.verifyBVExpr []) (.const expr [])) (.const cert []) := lhs | none
  return (expr, cert)

/-- The certificate axioms `module` declares, each with its expression and
certificate definitions, failing on an axiom that mentions `bv_decide` or its
checker in any other shape. -/
def certificates (module : Name) (constants : Array (Name × ConstantInfo)) :
    IO (Array (Name × Name × Name)) := do
  let mut found := #[]
  for (n, ci) in constants do
    let .axiomInfo info := ci | continue
    let mentions := (n.toString.splitOn "bv_decide").length > 1 ||
      (info.type.find? (·.isConstOf ``Reflect.verifyBVExpr)).isSome
    match certificate? info with
    | some (expr, cert) => found := found.push (n, expr, cert)
    | none =>
      if mentions then
        throw <| IO.userError s!"check-bv-lrat: {n} in {module} is not a bv_decide certificate axiom"
  return found

/-- The definition `n` that `ax` names, as `env`'s kernel has it. -/
def definition (env : Environment) (ax n : Name) : IO Expr := do
  let some (.defnInfo d) := env.find? n
    | throw <| IO.userError s!"check-bv-lrat: {ax} names {n}, which is no definition"
  return d.value

/-- The formula `n` that `ax` names, which the kernel confirms. `lean` holds
Lean's own library and nothing else. -/
unsafe def formula (lean env : Environment) (ax n : Name) : IO BVLogicalExpr := do
  -- A numeral can go through an instance of Mathlib's.
  let value := (← definition env ax n).replace fun e =>
    if e.isAppOfArity ``OfNat.ofNat 3 && e.appFn!.appFn!.appArg!.isConstOf ``Nat && !e.hasLooseBVars then
      (Kernel.whnf env {} e).toOption
    else none
  let compile : CoreM BVLogicalExpr := do
    addAndCompile <| .defnDecl {
      name := `formula, levelParams := [], type := mkConst ``BVLogicalExpr, value, hints := .abbrev, safety := .safe }
    evalConst BVLogicalExpr `formula
  let bv ← try Prod.fst <$> compile.toIO { fileName := "", fileMap := default } { env := lean }
    catch e => throw <| IO.userError s!"check-bv-lrat: cannot compile {n} of {ax} over Lean's own library: {e}"
  unless Kernel.isDefEqGuarded env {} (mkConst n) (toExpr bv) do
    throw <| IO.userError s!"check-bv-lrat: the kernel does not confirm the value {n} of {ax} compiles to"
  return bv

/-- Writes `module`'s certificates from `env`, which imports it, to `dir`. -/
unsafe def extractModule (lean env : Environment) (dir : System.FilePath) (module : Name) : IO Unit := do
  let certs ← certificates module (← readModule module)
  if certs.isEmpty then
    throw <| IO.userError s!"check-bv-lrat: {module} declares no bv_decide certificate"
  IO.FS.createDirAll dir
  for (ax, expr, cert) in certs, i in [0:certs.size] do
    let bv ← formula lean env ax expr
    -- `bv_decide` stores the certificate as textual LRAT, even where the
    -- solver wrote binary, and cake_lpr reads that text as it is.
    let .lit (.strVal lrat) ← definition env ax cert
      | throw <| IO.userError s!"check-bv-lrat: the certificate {cert} of {ax} is no string literal"
    unless Reflect.verifyBVExpr bv lrat do
      throw <| IO.userError s!"check-bv-lrat: Lean's checker rejects the certificate of {ax}"
    -- The printer `bv_decide` gives its SAT solver the CNF with. It keeps the
    -- clauses in order, so the `n`th, from 1, has the LRAT clause ID `n` that
    -- Lean's checker gives it, and prints variable `v` as `v + 1`, which that
    -- checker undoes in the certificate, since DIMACS has no variable 0.
    IO.FS.writeFile (dir / s!"{i}.cnf") (cnfOf bv).dimacs
    IO.FS.writeFile (dir / s!"{i}.lrat") lrat
    IO.FS.writeFile (dir / s!"{i}.name") ax.toString

unsafe def extract (dir : System.FilePath) (modules : Array Name) : IO Unit := do
  -- `loadExts` needs it, and each import turns it off again.
  enableInitializersExecution
  let lean ← importModules #[{ module := `Std.Tactic.BVDecide }] {} (loadExts := true)
  -- Without `loadExts`, none of the module's initializers or extensions runs.
  let env ← importModules (modules.map ({ module := ·, importAll := true })) {} (loadExts := false)
  for module in modules do
    extractModule lean env (dir / module.toString) module

/-- The modules that `args` name, each itself or `@` a file of them. -/
def modulesOf (args : List String) : IO (Array Name) := do
  let mut names := #[]
  for arg in args do
    if arg.startsWith "@" then
      for line in ← IO.FS.lines (String.ofList (arg.toList.drop 1)) do
        names := names.push line.toName
    else
      names := names.push arg.toName
  if names.isEmpty || names.any (·.isAnonymous) then
    throw <| IO.userError "check-bv-lrat: no modules, or a name that is none"
  return names

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let usage := IO.userError
    "usage: check-bv-lrat (--scan (<module> | @<file of modules>)... | --extract=<dir> (<module> | @<file of modules>)...)"
  match args with
  | "--scan" :: rest =>
    for m in ← modulesOf rest do
      let certs ← certificates m (← readModule m)
      unless certs.isEmpty do
        IO.println s!"{m}\t{certs.size}"
    return 0
  | mode :: rest =>
    unless mode.startsWith "--extract=" do throw usage
    extract (mode.drop 10).toString (← modulesOf rest)
    return 0
  | _ => throw usage
