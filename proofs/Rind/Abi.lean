module
public import Aeneas.Std.WP
public import VerifiedGarbage.TCB.Code
public import VerifiedGarbage.TCB.Mem
@[expose] public section

namespace rind.abi

/-- A call binds one opaque Rust computation to its machine program and layout.
The architecture's closed linkage relation fixes all four observations. -/
structure Invocation (isa : VG.ISA) (α Code : Type)
    (run : Code → isa.State → List VG.Leak → isa.State → Prop) where
  rust : Aeneas.Std.Result α
  code : Code
  entry : isa.State → Prop
  frame : isa.State → isa.State → Prop
  output : isa.State → isa.State → α → Prop

/-- Structured programs use the instruction model's execution relation.
A control-flow graph instead supplies its entry label and graph run. -/
abbrev Call (isa : VG.ISA) (α : Type) := Invocation isa α (VG.Prog isa) (VG.Exec isa)

/-- The only memory that may change belongs to the listed regions. -/
def Outside (regions : List VG.Region) (before after : VG.Mem) : Prop :=
  ∀ x, (∀ r ∈ regions, ¬ r.Contains x 1) → after x = before x

/-- Transfer only a postcondition proved by executing the linked program.
The caller supplies the entry layout. The proof must return within the
declared clobbers and establish the result for every matching readback. -/
def Sound {isa : VG.ISA} {α Code : Type} {run} (c : Invocation isa α Code run) : Prop :=
  ∀ Q : α → Prop, (∀ s, c.entry s → ∃ t u,
    run c.code s t u ∧ c.frame s u ∧ ∀ r, c.output s u r → Q r) →
    Aeneas.Std.WP.spec c.rust Q

end rind.abi
