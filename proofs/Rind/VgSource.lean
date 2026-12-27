module
public import VerifiedGarbage.TCB.Registration

/-!
A bridge source is indexed by the symbol and the list vg-print consumes.
The kernel checks the program itself, including call bodies and frame
boundaries that assembly text cannot distinguish. RSA's internal routines
supply correctness and leakage separately, without a non-vacuity witness.
-/

@[expose] public section
namespace rind.vg
open VG

structure Source (target : Target) (routines : List (String × Prog target.isa)) (symbol : String) where
  code : Prog target.isa
  contract : Contract target.isa
  printed : routines.lookup symbol = some code
  functional : ∀ s, contract.pre s → ∃ t s',
    Exec target.isa code s t s' ∧ target.abiPreserved s s' ∧ contract.post s s'
  ct : ConstantTime target.isa contract.pre contract.pub code

variable {target : Target} {routines : List (String × Prog target.isa)} {symbol : String}

/-- Take the code and contract from the same proof. -/
def ofVerified {code : Prog target.isa} {k : Contract target.isa}
    (h : Verified target code k) (printed : routines.lookup symbol = some code) :
    Source target routines symbol :=
  ⟨code, k, printed, h.1, h.2.1⟩

end rind.vg
