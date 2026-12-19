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
  let abiRoot := root.toString == "rind.aarch64.aapcs64_call" ||
    root.toString == "rind.x86_64.sysv_x86_64_call"
  let some info := env.find? root | throwError "missing contract {root}"
  let mut seen := visited
  let mut pending := info.type.getUsedConstantsAsSet.toList
  while let name :: rest := pending do
    pending := rest
    if seen.contains name then continue
    seen := seen.insert name
    let some decl := env.find? name | throwError "unknown dependency {name} of {root}"
    if let some idx := env.getModuleIdxFor? name then
      if (`VerifiedGarbage.Spec).isPrefixOf env.header.moduleNames[idx.toNat]! then
        throwError "{root} depends on VG specification {name}"
    -- The ABI relation is an internal architecture inventory. Its concrete
    -- linkage cases may carry implementation specifications, while the ABI
    -- axiom's exported type remains `Linked c → abi.Sound c`.
    if abiRoot && name.toString.endsWith ".Linked" then continue
    if let .inductInfo i := decl then pending := i.ctors ++ pending
    let deps := if decl.isTheorem then decl.type.getUsedConstantsAsSet else decl.getUsedConstantsAsSet
    pending := deps.toList ++ pending
  return seen

/-- Check a standalone routine pinned outside a witness inventory. -/
elab "#check_spec_boundary " id:ident : command => do
  liftCoreM do discard <| checkSpecBoundary (← realizeGlobalConstNoOverloadWithInfo id) {}
