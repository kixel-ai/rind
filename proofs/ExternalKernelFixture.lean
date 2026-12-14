import Lean

/-! `admin/external-kernels --fixtures`'s inputs, beside
`KernelReplayFixture`: a clean private theorem both external kernels must
accept, an axiom standing in for one of rind's pins with a proof from it,
which both kernels must refuse unless allowed the axiom and accept once
allowed it, and a theorem of `False` over it the kernel never saw, which
every kernel allowed the axiom must reject. No library builds it, and no proof can import it, so its axiom
is no part of the trust base `admin/ledger` lists; `admin/prove` compiles it
alone. -/

-- Nat.land reaches division and remainder but does not itself import
-- the multiplication declaration con-ron needs to certify it.
private theorem clean (x y : Nat) : Nat.land x y % 2 < 2 := Nat.mod_lt _ (by decide)

open Lean in
run_meta addDecl <| .axiomDecl {
  name := `pinnedAssumption, levelParams := [], type := mkConst ``True, isUnsafe := false }

theorem usesPin : True := pinnedAssumption

open Lean in
run_meta withOptions (debug.skipKernelTC.set · true) do
  addDecl <| .thmDecl
    { name := `badPin, levelParams := [], type := mkConst ``False, value := mkConst `pinnedAssumption }
