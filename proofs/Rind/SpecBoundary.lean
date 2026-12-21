module
public import Lean
public meta import Lean

open Lean Elab Command
public meta section

namespace rind

/-- Follow a contract's type, including definitions and structure fields.
Theorem bodies may use VG to prove equivalence. Check module provenance
because namespaces need not match file names. -/
def checkSpecBoundary (root : Name) (visited : NameSet) : CoreM NameSet := do
  let env := (← getEnv).setExporting false
  let some info := env.find? root | throwError "missing contract {root}"
  let mut seen := visited
  let mut pending := info.type.getUsedConstantsAsSet.toList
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

/-- Check a standalone routine pinned outside a witness inventory. -/
elab "#check_spec_boundary " id:ident : command => do
  liftCoreM do discard <| checkSpecBoundary (← realizeGlobalConstNoOverloadWithInfo id) {}
