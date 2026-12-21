module
public import VerifiedGarbage.TCB.Code

open VG

namespace rind.witness

/-- Run only the forms used in the pinned kernels. Failure to finish within
the given nesting and loop depth produces no witness. -/
@[expose] public def finish (M : ISA) : Nat → Prog M → M.State → Option M.State
  | 0, _, _ => none
  | _ + 1, .block is, s => (execBlock M is s).map Prod.fst
  | n + 1, .seq a b, s => (finish M n a s).bind (finish M n b)
  | n + 1, .ite c a b, s => do
    if ← M.eval c s then finish M n a s else finish M n b s
  | n + 1, .call _ body, s => do
    let t ← M.call s
    M.ret t (← finish M n body t)
  | n + 1, .loop a c, s => do
    let u ← finish M n a s
    if ← M.eval c u then finish M n (.loop a c) u else some u
  | _, _, _ => none

end rind.witness
