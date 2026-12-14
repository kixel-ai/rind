module
public import Rind.HypothesisWitness
public meta section

register_option rind.requireBvWitness : Bool := {
  defValue := false
  descr := "require a checked hypothesis witness before each bitvector pin in this module"
}

open Lean in
-- Lean.Meta.nativeEqTrue applied to the two auxiliary definitions built
-- by LratCert.toReflectionProof. The kernel checks their argument types.
private meta def isBvAxiom (env : Environment) (name : Name) : Bool := Id.run do
  unless (name.toString.splitOn "._native.bv_decide.ax_").length == 2 do return false
  let some info := env.find? name | return false
  let .app (.app (.app (.const ``Eq [.succ .zero]) (.const ``Bool [])) lhs)
      (.const ``Bool.true []) := info.type | return false
  let .app (.app (.const ``Std.Tactic.BVDecide.Reflect.verifyBVExpr []) (.const _ []))
      (.const _ []) := lhs | return false
  return info.levelParams.isEmpty

open Lean Elab Command in
/-- Fails unless the theorem rests only on Lean's axioms, `bv_decide`'s, and
exactly the additional axioms named after it. -/
elab "#bv_axioms " id:ident extra:ident* : command => do
  let thm ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let allowed ← liftCoreM <| extra.toList.mapM fun name => realizeGlobalConstNoOverloadWithInfo name.raw
  let axs ← liftCoreM <| collectAxioms thm
  let env := (← getEnv).setExporting false
  let other := axs.filter fun a =>
    a != ``propext && a != ``Classical.choice && a != ``Quot.sound && !allowed.contains a &&
      !isBvAxiom env a
  unless other.isEmpty do throwError "{thm} depends on axioms: {other}"
  let missing := allowed.filter fun a => !axs.contains a
  unless missing.isEmpty do throwError "{thm} no longer depends on axioms: {missing}"
  if rind.requireBvWitness.get (← getOptions) then
    unless (rind.witness.checked.getState (← getEnv)).contains thm do
      throwErrorAt id "missing hypothesis witness for {thm}"

end
