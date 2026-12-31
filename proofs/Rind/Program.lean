module
public import Lean
public meta import Lean

open Lean Meta Elab Term
public meta section

-- Compute the reverse dependencies of specification constants in the program
-- generator. Only those applications need specialization.
private def generators (e : Expr) : CoreM NameSet := do
  let env ← getEnv
  let mut parents : NameMap (List Name) := {}
  let mut seen : NameSet := {}
  let mut todo := e.getUsedConstantsAsSet.toList
  let mut specs := []
  while let n :: rest := todo do
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    if (env.getModuleIdxFor? n).any fun idx =>
        (`VerifiedGarbage.Spec).isPrefixOf env.header.moduleNames[idx.toNat]! then
      specs := n :: specs
    let some ci := env.find? n | throwError "unknown program dependency {n}"
    let deps := if ci.isTheorem then ci.type.getUsedConstantsAsSet else ci.getUsedConstantsAsSet
    for d in deps do
      parents := parents.insert d (n :: (parents.find? d).getD [])
      todo := d :: todo
  let mut result : NameSet := {}
  while let n :: rest := specs do
    specs := rest
    if result.contains n then continue
    result := result.insert n
    specs := (parents.find? n).getD [] ++ specs
  return result

/-- Specialize the generator at its fixed curve or parameter set. Use
`whnf` for P-256 to reduce projections through the nested curve records.
The registration must still typecheck against this program by reduction. -/
elab "specialize_program% " eager:("whnf ")? t:term : term => do
  let e ← instantiateMVars (← elabTermAndSynthesize t none)
  let bad ← generators e
  withTransparency .all do
    Meta.transform e (pre := fun x => do
      if !x.getUsedConstantsAsSet.toList.any bad.contains then return .done x
      -- Reduce closed field coordinates before descending into their
      -- definitions. In particular Ed25519's d uses a recursive inverse.
      if x.isAppOfArity ``Fin.val 2 && !x.hasFVar then
        if let .ok y := Kernel.whnf (← getEnv) {} x then
          if y.isRawNatLit then return .done y
      -- Apply a projected generator to its fixed arguments before
      -- traversing it (Ed25519 selects the point operation by a Bool).
      if x.getAppNumArgs > 1 && x.getAppFn.constName?.any (fun n =>
          n == `VG.Impl.Ed25519.X86_64.Point64.Ops.dbl || n == `VG.Impl.Ed25519.X86_64.Point64.Ops.add) then
        let y ← whnf x
        if y != x then return .visit y
      -- A generator can map a fixed optional curve to a call name. Reduce
      -- the map before traversing its otherwise unused curve type argument.
      if x.isAppOfArity ``Option.map 4 then
        let y ← whnf x
        if y != x then return .visit y
      if x.isLet || x.isProj || x.isHeadBetaTarget || x.getAppFn.constName?.any bad.contains then
        if eager.isNone && !x.isProj && !x.isLet then
          if let some y ← unfoldDefinition? x then return .visit y.headBeta
        let y ← whnf x
        if y != x then return .visit y
        -- For instance the index bound in Keccak's round-constant table.
        -- The boundary check follows the lemma's type, as for other proofs.
        if ← isProof x then
          -- Bounds can still name a hash word or curve field size.
          let ty ← deltaExpand (← inferType x) bad.contains
          return .done (← mkAuxTheorem ty x)
        throwError "cannot specialize {x.getAppFn}"
      return .continue)

/-- Close an equality by reduction in the kernel alone, which computes the closed
inverse defining Ed25519's d directly, where the elaborator would unfold it. -/
elab "program_rfl" : tactic => do
  let g ← Tactic.getMainGoal
  let some (_, lhs, _) := (← g.getType).eq? | throwError "expected program equality"
  g.assign (← mkEqRefl lhs)
