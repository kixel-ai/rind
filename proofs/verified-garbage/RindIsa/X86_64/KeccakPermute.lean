-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

module
public import RindIsa.X86_64
@[expose] public section

/-!
# The four-way Keccak-f[1600] rounds of `sha3_keccak4x_avx2::permute`

XKCP's AVX2 rounds, each YMM register holding one lane of four states. A
round reads the state at RDI and writes the next at RSI: the caller's 25
vectors and 800 bytes the block reserves on the stack, which alternate.
YMM0–YMM4 hold θ's column parities, YMM5–YMM9 its mixes, and YMM10–YMM14 a
row's lanes after ρ and π. R8 points at the byte shuffles that rotate by 8
and 56, then the round constants, each in all four elements.

`enter` is θ and the first row of a round, which carries ι, then counts the
round. `head` is the other four rows, which also sum the parities of the
next state, then swaps the buffers. So the block runs `enter`, then
`head; enter` while rounds remain: the 24th round writes only its first row.
-/

namespace Rind.X86_64.KeccakPermute

open VG VG.X86_64

/-- `ymm0`–`ymm15` by number. -/
def y : Nat → XReg
  | 0 => .xmm0 | 1 => .xmm1 | 2 => .xmm2 | 3 => .xmm3 | 4 => .xmm4 | 5 => .xmm5
  | 6 => .xmm6 | 7 => .xmm7 | 8 => .xmm8 | 9 => .xmm9 | 10 => .xmm10 | 11 => .xmm11
  | 12 => .xmm12 | 13 => .xmm13 | 14 => .xmm14 | _ => .xmm15

/-- θ's parity of column `x`, and lane `x` of the first row once it is written. -/
def c (x : Nat) : XReg := y x
/-- θ's mix for column `x`. -/
def d (x : Nat) : XReg := y (5 + x)
/-- Lane `x` of a row after ρ and π. -/
def b (x : Nat) : XReg := y (10 + x)

def m (r : Reg) (disp : Nat) : MemOp := { base := r, disp := disp }

def vbin (op : VBinOp) (dst a b : XReg) : Instr := .vg (.vop (.vbin op .l256 dst a b))
def vload (op : VBinOp) (dst a : XReg) (src : MemOp) : Instr := .vg (.vbinLoad op .l256 dst a src)
def shift (op : XShiftOp) (dst a : XReg) (n : Nat) : Instr :=
  .vg (.vop (.vshift op .l256 dst a (BitVec.ofNat 8 n)))
def store (dst : MemOp) (r : XReg) : Instr := .vg (.vmovdquStore .l256 dst r)

/-- FIPS 202's ρ offsets, lane `x + 5y` at index `x + 5y`. -/
def rho : List Nat :=
  [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]

/-- The lane π moves to column `x` of row `y`, which is in column `(x + 3y) % 5`. -/
def src (x y : Nat) : Nat := (x + 3 * y) % 5 + 5 * x

/-- Rotate `r` left by `n`: by the byte shuffles for 8 and 56, else as two
shifts through YMM15. -/
def rot (r : XReg) (n : Nat) : List Instr :=
  if n = 0 then []
  else if n = 8 then [vload .vpshufb r r (m .r8 0)]
  else if n = 56 then [vload .vpshufb r r (m .r8 32)]
  else [shift .psrlq .xmm15 r (64 - n), shift .psllq r r n, vbin .vpor r r .xmm15]

/-- Row `y`'s five lanes after θ, ρ and π, into YMM10–YMM14. -/
def lanes (y : Nat) : List Instr := (List.range 5).flatMap fun x =>
  vload .vpxor (b x) (d ((x + 3 * y) % 5)) (m .rdi (32 * src x y)) :: rot (b x) (rho[src x y]!)

/-- χ of the first row, with ι, into YMM0–YMM4 and the new state. -/
def chi0 : List Instr := (List.range 5).flatMap fun x =>
  [vbin .vpandn (c x) (b ((x + 1) % 5)) (b ((x + 2) % 5)), vbin .vpxor (c x) (c x) (b x)] ++
    (if x = 0 then [vload .vpxor (c 0) (c 0) (m .rdx 0)] else []) ++ [store (m .rsi (32 * x)) (c x)]

/-- χ of row `y`, into the new state and summed into the parities. -/
def chi (y : Nat) : List Instr := (List.range 5).flatMap fun x =>
  [vbin .vpandn .xmm15 (b ((x + 1) % 5)) (b ((x + 2) % 5)), vbin .vpxor .xmm15 .xmm15 (b x),
   vbin .vpxor (c x) (c x) .xmm15, store (m .rsi (32 * (5 * y + x))) .xmm15]

/-- θ's mixes: the parity to the left xor that to the right rotated by one,
as an add and a shift. -/
def theta : List Instr := (List.range 5).flatMap fun x =>
  [shift .psrlq .xmm15 (c ((x + 1) % 5)) 63, vbin .vpaddq (d x) (c ((x + 1) % 5)) (c ((x + 1) % 5)),
   vbin .vpor (d x) (d x) .xmm15, vbin .vpxor (d x) (d x) (c ((x + 4) % 5))]

/-- The first state's column parities. -/
def parity : List Instr := (List.range 5).flatMap fun x =>
  .vg (.vmovdquLoad .l256 (c x) (m .rdi (32 * x))) ::
    (List.range' 1 4).map fun j => vload .vpxor (c x) (c x) (m .rdi (32 * (x + 5 * j)))

/-- Reserve the second buffer, aligned, and point at the first round constant. -/
def setup : List Instr :=
  [.vg (.mov .r11 (.reg .rsp)), .aluRsp .and 0xffffffe0, .aluRsp .sub 800,
   .vg (.mov .rsi (.reg .rsp)), .lea .rdx (m .r8 64), .vg (.mov32 .rax (.imm 24))] ++ parity

def enter : List Instr := theta ++ lanes 0 ++ chi0 ++ [.vg (.alu32 .sub .rax (.imm 1))]

def head : List Instr :=
  ((List.range' 1 4).flatMap fun y => lanes y ++ chi y) ++
    [.xchg .rdi .rsi, .vg (.alu .add .rdx (.imm 32))]

def prog : Prog isa :=
  .seq (.block setup) <|
  .seq (.seq (.block enter)
    (.ite (.vg .ne) (.loop (.seq (.block head) (.block enter)) (.vg .ne)) (.block []))) <|
  .block [.movRsp .r11]

end Rind.X86_64.KeccakPermute
