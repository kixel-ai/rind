import Lean
import Rind.BvAxioms

/-! `admin/external-kernels --fixtures`'s inputs, beside
`KernelReplayFixture`: a clean private theorem both external kernels must
accept, an axiom standing in for one of rind's pins with a proof from it,
which both kernels must refuse unless allowed the axiom and accept once
allowed it, and a theorem of `False` over it the kernel never saw, which
every kernel allowed the axiom must reject. The axiom audits must also
distinguish a real bv_decide certificate from a forged axiom. No library
builds this module, and no proof can import it, so its axioms are no part
of the trust base `admin/ledger` lists. `admin/prove` compiles it alone. -/

-- Nat.land reaches division and remainder but does not itself import
-- the multiplication declaration con-ron needs to certify it (UPSTREAM.md, con-ron).
private theorem clean (x y : Nat) : Nat.land x y % 2 < 2 := Nat.mod_lt _ (by decide)

open Lean in
run_meta addDecl <| .axiomDecl {
  name := `pinnedAssumption, levelParams := [], type := mkConst ``True, isUnsafe := false }

theorem usesPin : True := pinnedAssumption

open Lean in
run_meta withOptions (debug.skipKernelTC.set · true) do
  addDecl <| .thmDecl
    { name := `badPin, levelParams := [], type := mkConst ``False, value := mkConst `pinnedAssumption }

-- Even a Boolean equality with the right name must call the LRAT checker.
open Lean in
run_meta addDecl <| .axiomDecl {
  name := `fake._native.bv_decide.ax_1_5, levelParams := [], isUnsafe := false
  type := mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.false) (mkConst ``Bool.true) }

theorem usesFake : false = true := fake._native.bv_decide.ax_1_5

/-- info: rind.witness.noArguments witnesses usesFake; outside facts: [] -/
#guard_msgs in
#check_witness usesFake using rind.witness.noArguments

/-- error: usesFake depends on axioms: [fake._native.bv_decide.ax_1_5] -/
#guard_msgs in
#bv_axioms usesFake

theorem checkedBV (x : BitVec 4) : (x + 1) * (x + 1) = x * x + 2 * x + 1 := by bv_decide
theorem checkedBVWitness : hypotheses_of% checkedBV := ⟨0#4, trivial⟩

/-- info: checkedBVWitness witnesses checkedBV; outside facts: [] -/
#guard_msgs in
#check_witness checkedBV using checkedBVWitness
#bv_axioms checkedBV
