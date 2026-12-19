module

public import VerifiedGarbage.Impl.Weierstrass.X86_64.Naf

/-! Direct generator-table lookup for public width-seven NAF digits. -/

@[expose] public section

namespace VG.Impl.Weierstrass.X86_64.Joint
open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Weierstrass

/-- `rax = (a - 1) e` for the magnitude `a` in `r8`, where an entry of the
table is `e = 16 n` bytes after the one before it, or, in a table of only the
odd multiples (`odd`), `e = 8 n` bytes after the one an even magnitude below
it would have: a shift for `e` of 32 or 64, else a product through `rcx` and
`rdx`. -/
def fixedOffset (n : Nat) (odd : Bool := false) : List Instr :=
  if (if odd then 8*n else 16*n) = 64 then [.mov .rax (.reg .r8),.alu .sub .rax (.imm 1),.shift .shl .rax 6]
  else if (if odd then 8*n else 16*n) = 32 then [.mov .rax (.reg .r8),.alu .sub .rax (.imm 1),.shift .shl .rax 5]
  else [.mov .rax (.reg .r8),.alu .sub .rax (.imm 1),
    .mov32 .rcx (.imm (BitVec.ofNat 32 (if odd then 8*n else 16*n))),.mul .rcx]

/-- The address in `rdx` of the entry of the affine table at `tsym` of the
magnitude `a` in `r8`: entries of `16 n` bytes, for consecutive multiples, or
only for the odd ones (`odd`). -/
def fixedAddress (n : Nat) (tsym : String) (odd : Bool := false) : List Instr :=
  fixedOffset n odd ++ [.leaSym .rdx tsym,.alu .add .rdx (.reg .rax)]

def fixedLoad (K : WinCfg) (tsym : String) (odd : Bool := false) : List Instr :=
  fixedAddress K.M.n tsym odd ++
  Naf.copyPieces K.M.n (fun i => tblAt (16*i)) (fun i => sc (K.E.x+16*i)) ++
  setConst K.M.n K.E.z K.one

def fixedEntry (K : WinCfg) (tsym : String) : Prog isa :=
  .seq (.block [.alu .cmp .r8 (.imm 128)]) <|
    .ite .b (.block (fixedLoad K tsym)) (.block (
      [.mov32 .rax (.imm 256),.alu .sub .rax (.reg .r8),.mov .r8 (.reg .rax)] ++
      fixedLoad K tsym ++ VG.Impl.Mont.X86_64.sub K.M K.E.y K.zero K.E.y))

/-- `fixedEntry` for an odd digit of `±1 … ±255` in sixteen bits, from a table
of only the odd multiples. -/
def fixedEntryW (K : WinCfg) (tsym : String) : Prog isa :=
  .seq (.block [.alu .cmp .r8 (.imm 256)]) <|
    .ite .b (.block (fixedLoad K tsym true)) (.block (
      [.mov32 .rax (.imm 65536),.alu .sub .rax (.reg .r8),.mov .r8 (.reg .rax)] ++
      fixedLoad K tsym true ++ VG.Impl.Mont.X86_64.sub K.M K.E.y K.zero K.E.y))

end VG.Impl.Weierstrass.X86_64.Joint
