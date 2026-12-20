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
    let env ← getEnv
    Meta.transform e (pre := fun x => do
      if !x.getUsedConstantsAsSet.toList.any bad.contains then return .done x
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
          -- Vector bounds can mention a specification's word alias even
          -- after specialization. Unfold those definitions in the statement
          -- and let the kernel check the original proof at the reduced type.
          let ty ← Meta.transform (← inferType x) (pre := fun t => do
            if let some n := t.getAppFn.constName? then
              if (env.getModuleIdxFor? n).any fun idx =>
                  (`VerifiedGarbage.Spec).isPrefixOf env.header.moduleNames[idx.toNat]! then
                if let some u ← unfoldDefinition? t then return .visit u.headBeta
            return .continue)
          return .done (← mkAuxTheorem ty x)
        throwError "cannot specialize {x.getAppFn}"
      return .continue)
