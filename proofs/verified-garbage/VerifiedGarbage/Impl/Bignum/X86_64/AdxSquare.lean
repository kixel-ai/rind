module

public import VerifiedGarbage.Impl.Bignum.X86_64.AdxSquareWide
public import VerifiedGarbage.Impl.Bignum.X86_64.AdxRotate8
public import VerifiedGarbage.Impl.Bignum.X86_64.AdxSquareGrouped

/-! ADX squaring and Montgomery reduction. -/

@[expose] public section

namespace VG.Impl.Bignum.X86_64.AdxSquare
open VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Adx

/-- Store a row's final carry and advance the public row index and window. -/
def crossTail : List Instr :=
  [.store (ix .r8 .r14) .rcx, .alu .add .r8 (.imm 8), .alu .add .rbp (.imm 1),
    .alu .cmp .rbp (.reg .r10)]

/-- Row `i` adds `a_i` times `a_0, …, a_{i-1}` at word `i` of the product,
by the multiply-add `row` (`r8 += rdx · [r9]` over `rbp` words, its carry
word in `rcx`). Only products strictly below the diagonal are accumulated. -/
def crossRowWith (row : Prog isa) : Prog isa :=
  .seq (.block [.mov .rdx (.mem (ix .r9 .rbp))])
    (.seq row (.block crossTail))

/-- Clear the product buffer, then accumulate its off-diagonal products, by
the rows `crossRowWith row`. `r8` addresses `2 w + 2` words; `r9` addresses
the input; `rbx = w ≥ 2`. -/
def crossWith (row : Prog isa) : Prog isa :=
  .seq Adx.zeroWin (.seq (.block [.mov .r10 (.reg .rbx), .mov32 .rbp (.imm 1), .alu .add .r8 (.imm 8)])
    (.loop (crossRowWith row) .ne))

def cross : Prog isa := crossWith AdxSquareWide.generalRow

def diagonalHead : List Instr :=
  [.mov .rdx (.mem (ix .r9 .rbp)), .mov .r11 (.mem (ix .r8 .r14)),
    .mov .r12 (.mem (ix .r8 .r14 8))]

def diagonalTail : List Instr :=
  [.store (ix .r8 .r14) .r11, .store (ix .r8 .r14 8) .r12, .mov .r15 (.reg .rbx),
    .alu .add .rbp (.imm 1), .alu .add .r14 (.imm 2), .alu .cmp .rbp (.reg .r10)]

/-- Process one pair of cross-product words and one diagonal product, by
`core`. -/
def diagonalStepWith (core : List Instr) : Prog isa :=
  .seq (.block diagonalHead) (.seq (.block core) (.block diagonalTail))

/-- Double the cross products and add every diagonal square, by the steps
`diagonalStepWith core`. `r10 = w > 0`, `r8` is the product buffer and `r9`
the input. -/
def diagonalWith (core : List Instr) : Prog isa :=
  .seq (.block [.alu32 .xor .r15 (.reg .r15), .alu32 .xor .rbp (.reg .rbp), .alu32 .xor .r14 (.reg .r14)])
    (.loop (diagonalStepWith core) .ne)

/-- The unreduced square, at `aAcc + 16`, using the adjacent `aAcc` and
`aTmp` storage, with the diagonal `diag`. Each off-diagonal product is
computed only once. -/
def rawSquareWith (diag : Prog isa) (a : Nat) : Prog isa :=
  .seq (.block (Adx.setup a)) (.seq cross
    (.seq (.block (Adx.setup a)) (.seq (.block [.mov .r10 (.reg .rbx)]) diag)))

/-- Montgomery cancellation multiplier for the window's low word. -/
def redcHead : List Instr :=
  [.mov .rdx (.mem (at0 .r8)), .mulx .rax .rdx (.mem (hdr sMinv))]

/-- Add the multiplication carry and the previous row's high carry to the
window's top word. The new high carry stays in `r10`, avoiding propagation
through the still-unprocessed upper half of the square. -/
def redcTail : List Instr :=
  [.mov .rax (.mem (ix .r8 .r14)), .alu32 .xor .rsi (.reg .rsi),
    .alu .add .rax (.reg .rcx), .alu .adc .rsi (.imm 0),
    .alu .add .rax (.reg .r10), .alu .adc .rsi (.imm 0),
    .store (ix .r8 .r14) .rax, .mov .r10 (.reg .rsi), .alu .add .r8 (.imm 8)]

/-- One Montgomery cancellation row, by `head` (the multiplier into `rdx`, as
`redcHead`) and the multiply-add `row`. `r9` is the modulus, `rbp` its
length, `r8` the moving window and `r10` the pending high carry. -/
def redcRowWith (head : List Instr) (row : Prog isa) : Prog isa :=
  .seq (.block head) (.seq row (.seq (.block redcTail) (.block Adx.rowEnd)))

def redcRow : Prog isa := redcRowWith redcHead AdxSquareWide.row

def redcSetup : List Instr :=
  [.mov .r8 (.mem (hdr (sArr Public.aAcc))), .alu .add .r8 (.imm 16),
    .mov .r9 (.mem (hdr (sArr Public.aN))), .mov .rbp (.mem (hdr sW)), .alu32 .xor .r10 (.reg .r10)]

/-- Materialize the last row's high carry in the result's padding words. -/
def redcFinish : List Instr :=
  [.store (ix .r8 .rbp) .r10, .alu32 .xor .rax (.reg .rax), .store (ix .r8 .rbp 8) .rax]

/-- Montgomery reduction of the `2 w` words at `aAcc + 16`, by the rows
`redcRowWith head row`. -/
def redcWith (head : List Instr) (row : Prog isa) : Prog isa :=
  .seq (.block redcSetup) (.seq (.loop (redcRowWith head row) .ne) (.block redcFinish))

def redc : Prog isa := redcWith redcHead AdxSquareWide.row

def redcTest : List Instr :=
  [.mov .rax (.mem (hdr sW)), .alu .and .rax (.imm 7), .alu .cmp .rax (.imm 0)]

/-- Montgomery square using one copy of each off-diagonal product, with the
diagonal `diag` and the reduction `red`. -/
def montSquareWith (diag red : Prog isa) (o a : Nat) : Prog isa :=
  .seq (rawSquareWith diag a)
    (.seq red (.seq (.block [.mov .r10 (.mem (hdr (sArr Public.aN)))]) (Adx.finish o)))

/-- The squaring for `w` a multiple of 4 but not of 8, which takes the
four-word diagonal and the general reduction. -/
def montSquare4 (o a : Nat) : Prog isa := montSquareWith AdxSquareGrouped.diagonal redc o a

end VG.Impl.Bignum.X86_64.AdxSquare
