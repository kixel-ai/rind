import Lean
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
- `--extract=<dir> <module>` imports the module and, for its `n`th certificate
  axiom `verifyBVExpr exprDef certDef = true`, evaluates `exprDef` and
  `certDef` with the compiled code `bv_decide` itself ran, and writes
  `<dir>/<n>.cnf`, the CNF `verifyBVExpr` checks the certificate against, as
  DIMACS; `<dir>/<n>.lrat`, the certificate as textual LRAT, which cake_lpr
  reads; and `<dir>/<n>.name`, the axiom's name.

Soundness boundary. Lean proves in its kernel that `verifyBVExpr bv cert =
true` makes `bv` unsatisfiable (`unsat_of_verifyBVExpr_eq_true`), through the
verified bit-blaster and Tseitin encoding, if the CNF `cnfOf bv` below is
unsatisfiable. cake_lpr checks that last fact, so Lean's compiled LRAT checker
drops out of what a proof's meaning trusts. What stays trusted is this file's
compiled evaluation of `exprDef`, `certDef` and `cnfOf`, which must compute
what the kernel's definitions do, and the DIMACS printer below. The axiom's
literal claim, that Lean's compiled checker returns `true`, also stays an
assumption about Lean's compiler; a proof that used it otherwise than through
`unsat_of_verifyBVExpr_eq_true` would rest on it.
-/

open Lean Std.Sat Std.Tactic.BVDecide

/-! Every name below that Lean's `bv_decide` defines comes from Lean v4.36.0,
which `proofs/lean-toolchain` pins. The `rfl` theorem fails this file's build
when `verifyBVExpr` derives its CNF another way, so a toolchain bump cannot
make this check another formula than the one the axiom is about. -/

/-- The CNF `verifyBVExpr` checks a certificate against. -/
def cnfOf (bv : BVLogicalExpr) : CNF Nat :=
  AIG.toCNF bv.bitblast.relabelNat

theorem verifyBVExpr_checks_cnfOf :
    Reflect.verifyBVExpr = fun bv cert => Reflect.verifyCert (Reflect.LratFormula.ofCnf (cnfOf bv)) cert :=
  rfl

/-- The certificate as textual LRAT. `bv_decide` stores binary LRAT by
default, which cake_lpr does not read. Whatever this parser does, cake_lpr
checks the text it prints against the CNF. -/
def lratText (cert : LratCert) : Except String String := do
  let proof ← LRAT.parseLRATProof cert.toUTF8
  return LRAT.lratProofToString proof

/-- Writes `cnf` as DIMACS, clauses in order, so the `n`th clause has the
LRAT clause ID `n` that `Reflect.LratFormula.ofCnf` gives it, and variable `v`
as `v + 1`, as `CNF.convertLRAT` numbers it, since DIMACS has no variable 0. -/
def writeDimacs (path : System.FilePath) (cnf : CNF Nat) : IO Unit := do
  let mut vars := 0
  let mut clauses := 0
  for clause in cnf do
    clauses := clauses + 1
    for (v, _) in clause do
      vars := max vars (v + 1)
  IO.FS.withFile path .write fun h => do
    h.putStrLn s!"p cnf {vars} {clauses}"
    for clause in cnf do
      h.putStrLn <| clause.foldl (init := "") (fun s (v, pos) =>
        s ++ (if pos then s!"{v + 1} " else s!"-{v + 1} ")) ++ "0"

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

unsafe def evalDef (α) (env : Environment) (n : Name) : IO α :=
  match env.evalConst α {} n (checkMeta := false) with
  | .ok v => pure v
  | .error e => throw <| IO.userError s!"check-bv-lrat: cannot evaluate {n}: {e}"

unsafe def extract (dir : System.FilePath) (module : Name) : IO Unit := do
  let certs ← certificates module (← readModule module)
  if certs.isEmpty then
    throw <| IO.userError s!"check-bv-lrat: {module} declares no bv_decide certificate"
  let env ← importModules #[{ module, importAll := true }] {} (loadExts := true)
  IO.FS.createDirAll dir
  for (ax, expr, cert) in certs, i in [0:certs.size] do
    let some (.defnInfo _) := env.find? expr
      | throw <| IO.userError s!"check-bv-lrat: {ax} names {expr}, which is no definition"
    let some (.defnInfo _) := env.find? cert
      | throw <| IO.userError s!"check-bv-lrat: {ax} names {cert}, which is no definition"
    let bv ← evalDef BVLogicalExpr env expr
    let text ← match lratText (← evalDef LratCert env cert) with
      | .ok text => pure text
      | .error e => throw <| IO.userError s!"check-bv-lrat: cannot parse the certificate of {ax}: {e}"
    writeDimacs (dir / s!"{i}.cnf") (cnfOf bv)
    IO.FS.writeFile (dir / s!"{i}.lrat") text
    IO.FS.writeFile (dir / s!"{i}.name") ax.toString

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let usage := IO.userError
    "usage: check-bv-lrat (--scan (<module> | @<file of modules>)... | --extract=<dir> <module>)"
  match args with
  | "--scan" :: rest =>
    let mut names : Array Name := #[]
    for arg in rest do
      if arg.startsWith "@" then
        for line in ← IO.FS.lines (String.ofList (arg.toList.drop 1)) do
          names := names.push line.toName
      else
        names := names.push arg.toName
    if names.isEmpty || names.any (·.isAnonymous) then throw usage
    for m in names do
      let certs ← certificates m (← readModule m)
      unless certs.isEmpty do
        IO.println s!"{m}\t{certs.size}"
    return 0
  | [mode, module] =>
    unless mode.startsWith "--extract=" && !module.toName.isAnonymous do throw usage
    extract (mode.drop 10).toString module.toName
    return 0
  | _ => throw usage
