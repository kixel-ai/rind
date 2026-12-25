module
public import Lean
public meta import Lean

open Lean Elab Command Meta
public meta section

namespace rind

/-- What a pin asserts: a definition's proposition, which lets a test state a
rule without assuming it, or else the constant's own statement. -/
def statement (info : ConstantInfo) : Expr :=
  if info.type.isProp then info.value?.getD info.type else info.type

/-- Follow a contract's type, including definitions and structure fields.
Theorem bodies may use VG to prove equivalence. Check module provenance
because namespaces need not match file names. -/
def checkSpecBoundary (root : Name) (visited : NameSet) : CoreM NameSet := do
  let env := (← getEnv).setExporting false
  let some info := env.find? root | throwError "missing contract {root}"
  let mut seen := visited
  let mut pending := (statement info).getUsedConstantsAsSet.toList
  while let name :: rest := pending do
    pending := rest
    if seen.contains name then continue
    seen := seen.insert name
    let some decl := env.find? name | throwError "unknown dependency {name} of {root}"
    -- The round constants are data used to build machine-code bytes. Keep
    -- checking every other dependency of the generated program.
    if name == `VG.Spec.Sha512.Ks then continue
    if let some idx := env.getModuleIdxFor? name then
      if (`VerifiedGarbage.Spec).isPrefixOf env.header.moduleNames[idx.toNat]! then
        throwError "{root} depends on VG specification {name}"
    if let .inductInfo i := decl then pending := i.ctors ++ pending
    let deps := if decl.isTheorem then decl.type.getUsedConstantsAsSet else decl.getUsedConstantsAsSet
    pending := deps.toList ++ pending
  return seen

/-- How a target builds a call from a `CallDesc`. -/
structure CallModel where
  /-- What builds the call, one of whose arguments is its program. -/
  call : Name
  /-- The constant-time claim about the model the call runs on. -/
  claim : Name
  /-- Which of the claim's arguments is the program. -/
  program : Nat

/-- Every way a target builds its described calls. -/
abbrev CallModels := List CallModel

/-- `#assembly_axiom` refuses a call without a constant-time theorem. Hold the
calls of the closed relation `family` that one of `models` builds to that too.
One of `theorems` must make the model's claim about the call's own program, as
the registry writes it: unfolding two programs to compare them takes seconds. -/
def checkTimed (family : InductiveVal) (models : CallModels) (theorems : List Name) : MetaM Unit :=
  withoutExporting do
  let claims ← theorems.mapM fun thm => return (thm, (← getConstInfo thm).type)
  let mut used : List Name := []
  for ctor in family.ctors do
    used := used ++ (← forallTelescope (← getConstInfo ctor).type fun _ linked => do
      let some call := linked.getAppArgs.back? | throwError "{ctor} names no call"
      let mut body := call
      repeat
        if models.any (body.isAppOf ·.call) then break
        let some next ← delta? body | break
        body := next.headBeta
      let some model := models.find? (body.isAppOf ·.call) | return []
      let timed ← claims.filterM fun (_, claim) => do
        unless claim.isAppOf model.claim do return false
        body.getAppArgs.anyM fun arg => withReducible <| isDefEq claim.getAppArgs[model.program]! arg
      if timed.isEmpty then throwError "{call.getAppFn} has no constant-time theorem"
      return timed.map (·.1))
  for thm in theorems do
    unless used.contains thm do throwError "{.ofConstName thm} times no call of {.ofConstName family.name}"

end rind
