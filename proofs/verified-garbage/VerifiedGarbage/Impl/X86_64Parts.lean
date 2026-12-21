module

public import VerifiedGarbage.TCB.X86_64.Isa
public import VerifiedGarbage.TCB.Code

/-! # Code in parts, some of which are calls, on x86-64

A generator that emits straight-line code as a list of `Part`s says which of
them are functions: written in place (`flatParts`), the code its proofs are
about, or called (`callParts`). -/

@[expose] public section

namespace VG.X86_64

/-- A part of straight-line code: instructions, or a function's. -/
inductive Part where
  | code (l : List Instr)
  | fn (name : String) (l : List Instr)

/-- The part's instructions. -/
def Part.flat : Part → List Instr
  | .code l => l
  | .fn _ l => l

/-- The parts' code in place. -/
def flatParts (ps : List Part) : List Instr := ps.flatMap Part.flat

/-- The parts' code in place, as a block. -/
def blockParts (ps : List Part) : Prog isa := .block (flatParts ps)

/-- The instructions `acc` and the parts, their functions called. -/
def callPartsFrom (acc : List Instr) : List Part → Prog isa
  | [] => .block acc
  | .code l :: ps => callPartsFrom (acc ++ l) ps
  | .fn n l :: ps => .seq (.block acc) (.seq (.call n (.block l)) (callPartsFrom [] ps))

/-- The parts' code, their functions called. -/
def callParts (ps : List Part) : Prog isa := callPartsFrom [] ps

end VG.X86_64
