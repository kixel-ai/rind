module

public import VerifiedGarbage.TCB.AArch64.Isa
public import VerifiedGarbage.TCB.Code

/-! # Code whose pieces are called, on AArch64

A generator takes a `Sh`, which says what it does with the pieces of itself
that occur many times: `Sh.inl` leaves them in place (the code its proofs are
about), and `Sh.call` calls them (the code as emitted). Code that calls keeps
the link register in a half of a vector register that nothing else of it uses
(`linked`). -/

@[expose] public section

namespace VG.AArch64

/-- A part of straight-line code: instructions, a function's, or the
instructions `l`, which are the function `n`'s if `b`, then `r`. -/
inductive Part where
  | code (l : List Instr)
  | fn (n : String) (l : List Instr)
  | opt (l : List Instr) (b : Bool) (n : String) (f r : List Instr)

/-- The part's instructions. -/
def Part.flat : Part → List Instr
  | .code l => l
  | .fn _ l => l
  | .opt l _ _ _ _ => l

/-- `acc`, then the parts' code in place. -/
def flatParts : List Instr → List Part → List Instr
  | acc, [] => acc
  | acc, p :: ps => flatParts (acc ++ p.flat) ps

/-- The instructions `acc`, then the parts, their functions called. -/
def callParts : List Instr → List Part → Prog isa
  | acc, [] => .block acc
  | acc, .code l :: ps => callParts (acc ++ l) ps
  | acc, .fn n l :: ps =>
    if acc.isEmpty && ps.isEmpty then .call n (.block l)
    else if acc.isEmpty then .seq (.call n (.block l)) (callParts [] ps)
    else if ps.isEmpty then .seq (.block acc) (.call n (.block l))
    else .seq (.block acc) (.seq (.call n (.block l)) (callParts [] ps))
  | acc, .opt _ b n f r :: ps =>
    if b then
      if acc.isEmpty then .seq (.call n (.block f)) (callParts r ps)
      else .seq (.block acc) (.seq (.call n (.block f)) (callParts r ps))
    else callParts (acc ++ r) ps

/-- What a generator does with its pieces. -/
structure Sh where
  /-- The function `name`. -/
  fn : String → Prog isa → Prog isa
  /-- The first part, then the others. -/
  blk : Part → List Part → Prog isa

/-- The pieces in place. -/
abbrev Sh.inl : Sh where
  fn _ c := c
  blk p ps := .block (flatParts p.flat ps)

/-- The pieces called. -/
abbrev Sh.call : Sh where
  fn := .call
  blk p ps := callParts [] (p :: ps)

/-- `c`, which calls (or writes the link register), the link register kept in the half `l` of `v` meanwhile. -/
def linked (v : VReg) (c : Prog isa) (l : Nat := 0) : Prog isa :=
  .seq (.block [.vop (.ins .d2 v l .x30)]) (.seq c (.block [.umov .x .x30 v l]))

end VG.AArch64
