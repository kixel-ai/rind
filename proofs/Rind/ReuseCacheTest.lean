module
public import Rind.ReuseCache
public import Rind.X86_64.MlDsaVerify
public import Rind.X86_64.P521Signature
open Aeneas Aeneas.Std Result rind.x86_64 rind.x86_64.nist

/-! What keeps each key's cache to one invariant
(`Rind.ReuseCache.TypesExternal`), from a module that, like every theorem's
but those that define the invariants, does not open the contract. -/

/-! ## `ReuseCache`'s modules export its steps, and nothing they promise -/

/--
info: Rind.ReuseCache.TypesExternal: [rind.reuseCache.Steps, rind.reuseCache.steps, rind.low.generic.reuse_cache.ReuseCache]
Rind.ReuseCache: []
-/
#guard_msgs in
run_cmd do
  let header := (← Lean.getEnv).header
  let exported (m : Lean.Name) : Lean.Elab.Command.CommandElabM Lean.MessageData := do
    let some i := header.moduleNames.idxOf? m | throwError "{m} is not imported"
    let names := header.moduleData[i]!.constNames.toList.filter fun n =>
      !n.isInternalDetail && !(``rind.reuseCache.Steps).isPrefixOf n || n == ``rind.reuseCache.Steps
    return m!"{m}: {names.mergeSort Lean.Name.lt}"
  Lean.logInfo m!"{← exported `Rind.ReuseCache.TypesExternal}\n{← exported `Rind.ReuseCache}"

/-! ## Nor does a module that defines an invariant say what it is -/

run_cmd do
  let env ← Lean.getEnv
  for n in [``Caches, ``P384.Caches, ``P521.Caches, ``KeepsPublicKey, ``KeepsPublicKey384, ``KeepsPublicKey521,
      ``MlDsaVerify.Owned] do
    let some c := env.find? n | throwError "{n} is gone"
    if c.hasValue then throwError "{n}'s body is exposed"

/-! ## So no theorem can give a key's cache another -/

/-- error: Unknown identifier `rind.reuseCache.Owns` -/
#guard_msgs in
example (key : P256SigningKey) (_ : rind.reuseCache.Owns key.public_key fun ep => ep.len.val = 0) : True := trivial

/--
error: Tactic `unfold` failed to unfold `KeepsPublicKey` in
  KeepsPublicKey key
-/
#guard_msgs in
example (key : P256SigningKey) (h : KeepsPublicKey key) : False := by unfold KeepsPublicKey at h

-- Keeping what satisfies some other predicate.
/--
error: Application type mismatch: The argument
  hbuild
has type
  B.call_once build () ⦃ ep => ↑ep.len = 0 ⦄
but is expected to have type
  B.call_once build () ⦃ ep =>
    ↑ep.len = 65 ∧ p256PublicKey (P256.scNat key.private_key.scalar) (List.take 65 ↑ep.bytes) ⦄
-/
#guard_msgs (substring := true) in
example {F : Type} (key : P256SigningKey) (h : KeepsPublicKey key) (C) (D)
    (B : core.ops.function.FnOnce F Unit high.ecdsa.EncodedPoint) (build : F)
    (hbuild : B.call_once build () ⦃ ep => ep.len.val = 0 ⦄) :
    rind.low.generic.reuse_cache.ReuseCache.get_or_build_now C D B key.public_key build ⦃ ep => ep.len.val = 0 ⦄ :=
  h.get_or_build_now B build hbuild
