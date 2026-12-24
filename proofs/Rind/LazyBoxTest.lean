module
public import Rind.X86_64.VgAesGcm
open Aeneas Aeneas.Std Result rind.x86_64

/-! What keeps each `LazyBox` to one invariant (`Rind.LazyBox`), from a module
that, like every theorem's but the one that defines the invariant, does not
open the contract. `Rind.ReuseCacheTest` checks the same of `ReuseCache`. -/

/-! ## The module exports the box's steps, and only that `empty` returns -/

run_cmd do
  let header := (← Lean.getEnv).header
  let some i := header.moduleNames.idxOf? `Rind.LazyBox | throwError "Rind.LazyBox is not imported"
  for n in header.moduleData[i]!.constNames do
    unless n.isInternalDetail || (``rind.lazyBox.Steps).isPrefixOf n || n == ``rind.lazyBox.steps ||
        n == ``rind.lazyBox.empty_ok || (`rind.low.generic.lazy_box.LazyBox).isPrefixOf n do
      throwError "Rind.LazyBox exports {n}"

/-! ## The module that defines the invariant does not say what it is -/

run_cmd do
  let some c := (← Lean.getEnv).find? ``VgCellFor | throwError "VgCellFor is gone"
  if c.hasValue then throwError "VgCellFor's body is exposed"

/-- error: Unknown identifier `rind.lazyBox.Owns` -/
#guard_msgs in
example (c : low.x86_64.aes_gcm_vg.LazyVgKey) (_ : rind.lazyBox.Owns c.ctx fun _ => False) : True := trivial
