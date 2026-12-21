-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

module
public import RindIsa.X86_64
@[expose] public section

/-!
# The eight-way SHA-256 block of `sha256x8::compress`

Each YMM register holds one 32-bit word of eight independent compressions.
RDI points at the eight chaining values, RSI at the eight blocks, and RDX at
a byte shuffle followed by each round constant in all eight elements.

The block reserves 2304 bytes of stack, aligned to 32: the schedule W₀ to
W₆₃, then the chaining values. It byte-swaps and transposes the message
words and the chaining values into that layout (`setup`), then runs the 64
rounds eight a pass in YMM8–YMM15. The first six passes also expand the
schedule sixteen words ahead (`sched`); the last two only consume it. RCX
walks the schedule and R9 the constants. Last, it adds the chaining values,
transposes back and stores them (`finish`).
-/

namespace Rind.X86_64.Sha256x8

open VG VG.X86_64

/-- `ymm0`–`ymm15` by number. -/
def y : Nat → XReg
  | 0 => .xmm0 | 1 => .xmm1 | 2 => .xmm2 | 3 => .xmm3 | 4 => .xmm4 | 5 => .xmm5
  | 6 => .xmm6 | 7 => .xmm7 | 8 => .xmm8 | 9 => .xmm9 | 10 => .xmm10 | 11 => .xmm11
  | 12 => .xmm12 | 13 => .xmm13 | 14 => .xmm14 | _ => .xmm15

def m (r : Reg) (disp : Nat) : MemOp := { base := r, disp := disp }

def vbin (op : VBinOp) (dst a b : XReg) : Instr := .vg (.vop (.vbin op .l256 dst a b))
def vload (op : VBinOp) (dst a : XReg) (src : MemOp) : Instr := .vg (.vbinLoad op .l256 dst a src)
def shift (op : XShiftOp) (dst a : XReg) (n : Nat) : Instr :=
  .vg (.vop (.vshift op .l256 dst a (BitVec.ofNat 8 n)))
def load (dst : XReg) (src : MemOp) : Instr := .vg (.vmovdquLoad .l256 dst src)
def store (dst : MemOp) (r : XReg) : Instr := .vg (.vmovdquStore .l256 dst r)

/-- Transpose the 8×8 words in `ymm x`–`ymm (x+7)` into `ymm t`–`ymm (t+7)`,
through both: unpack word pairs, then quadword pairs, then swap 128-bit
halves. -/
def transpose (x t : Nat) : List Instr :=
  ((List.range 4).flatMap fun p =>
    [vbin .vpunpckldq (y (t + 2 * p)) (y (x + 2 * p)) (y (x + 2 * p + 1)),
     vbin .vpunpckhdq (y (t + 2 * p + 1)) (y (x + 2 * p)) (y (x + 2 * p + 1))]) ++
  ((List.range 2).flatMap fun q => (List.range 2).flatMap fun p =>
    [vbin .vpunpcklqdq (y (x + 4 * q + 2 * p)) (y (t + 4 * q + p)) (y (t + 4 * q + p + 2)),
     vbin .vpunpckhqdq (y (x + 4 * q + 2 * p + 1)) (y (t + 4 * q + p)) (y (t + 4 * q + p + 2))]) ++
  ((List.range 4).flatMap fun c =>
    [.vg (.vop (.vperm2i128 (y (t + c)) (y (x + c)) (y (x + c + 4)) 0x20)),
     .vg (.vop (.vperm2i128 (y (t + c + 4)) (y (x + c)) (y (x + c + 4)) 0x31))])

/-- `src` rotated right by `n` into `dst`, through `tmp`. -/
def rot (dst tmp src : XReg) (n : Nat) : List Instr :=
  [shift .psrld dst src n, shift .pslld tmp src (32 - n), vbin .vpxor dst dst tmp]

/-- Σ: the xor of `src` rotated right by each of `ns`. -/
def bigSigma (dst t₁ t₂ src : XReg) (n₀ n₁ n₂ : Nat) : List Instr :=
  rot dst t₁ src n₀ ++ rot t₁ t₂ src n₁ ++ [vbin .vpxor dst dst t₁] ++
    rot t₁ t₂ src n₂ ++ [vbin .vpxor dst dst t₁]

/-- σ: the xor of `src` rotated right by `n₀` and `n₁` and shifted right by `sh`. -/
def smallSigma (dst t₁ t₂ src : XReg) (n₀ n₁ sh : Nat) : List Instr :=
  rot dst t₁ src n₀ ++ rot t₁ t₂ src n₁ ++ [vbin .vpxor dst dst t₁] ++
    [shift .psrld t₁ src sh, vbin .vpxor dst dst t₁]

/-- W at RCX + 512 + 32r, sixteen words after RCX + 32r's: σ₀ of the word
after the latter, plus it and the word nine after it, plus σ₁ of the word
two before. -/
def sched (r : Nat) : List Instr :=
  [load (y 6) (m .rcx (32 * r + 32))] ++ smallSigma (y 7) (y 1) (y 2) (y 6) 7 18 3 ++
  [vload .vpaddd (y 7) (y 7) (m .rcx (32 * r)), vload .vpaddd (y 7) (y 7) (m .rcx (32 * r + 288)),
   load (y 6) (m .rcx (32 * r + 448))] ++ smallSigma (y 0) (y 1) (y 2) (y 6) 17 19 10 ++
  [vbin .vpaddd (y 0) (y 0) (y 7), store (m .rcx (32 * r + 512)) (y 0)]

/-- The register of working variable `p` (`a` = 0 to `h` = 7) in round `r`
of a pass. -/
def reg (r p : Nat) : XReg := y (8 + (p + 8 - r % 8) % 8)

/-- Round `r` of a pass, which reads W at RCX + 32r and the constant at
R9 + 32r: `h` becomes the next `a`, and `d` the next `e`. -/
def round (r : Nat) : List Instr :=
  let a := reg r 0; let b := reg r 1; let c := reg r 2; let d := reg r 3
  let e := reg r 4; let f := reg r 5; let g := reg r 6; let h := reg r 7
  [vload .vpaddd (y 5) h (m .rcx (32 * r)), vload .vpaddd (y 5) (y 5) (m .r9 (32 * r)),
   vbin .vpand (y 3) e f, vbin .vpandn (y 4) e g, vbin .vpxor (y 3) (y 3) (y 4),
   vbin .vpaddd (y 5) (y 5) (y 3)] ++
  bigSigma (y 0) (y 1) (y 2) e 6 11 25 ++
  [vbin .vpaddd (y 5) (y 5) (y 0), vbin .vpaddd d d (y 5)] ++
  bigSigma (y 0) (y 1) (y 2) a 2 13 22 ++
  [vbin .vpor (y 3) a b, vbin .vpand (y 3) (y 3) c, vbin .vpand (y 4) a b,
   vbin .vpor (y 3) (y 3) (y 4), vbin .vpaddd (y 0) (y 0) (y 3), vbin .vpaddd h (y 5) (y 0)]

/-- Advance both pointers a pass and count it. -/
def next : List Instr :=
  [.vg (.alu .add .rcx (.imm 256)), .vg (.alu .add .r9 (.imm 256)), .vg (.alu32 .sub .rax (.imm 1))]

/-- A pass that also expands the schedule. -/
def expand : List Instr := (List.range 8).flatMap (fun r => sched r ++ round r) ++ next

/-- A pass that only consumes it. -/
def consume : List Instr := (List.range 8).flatMap round ++ next

/-- Save RSP, then reserve the buffer below it, aligned to 32. -/
def prologue : List Instr := [.vg (.mov .r11 (.reg .rsp)), .aluRsp .and 0xffffffe0, .aluRsp .sub 2304]

/-- W₀ to W₁₅ at RSP, and the chaining values at RSP + 2048 and in
YMM8–YMM15. -/
def gather : List Instr :=
  ((List.range 2).flatMap fun half =>
    ((List.range 8).flatMap fun j =>
      [load (y j) (m .rsi (64 * j + 32 * half)), vload .vpshufb (y j) (y j) (m .rdx 0)]) ++
    transpose 0 8 ++ (List.range 8).map fun i => store (m .rsp (256 * half + 32 * i)) (y (8 + i))) ++
  (List.range 8).map (fun j => load (y j) (m .rdi (32 * j))) ++ transpose 0 8 ++
  (List.range 8).map (fun i => store (m .rsp (2048 + 32 * i)) (y (8 + i)))

/-- Point RCX at W₀ and R9 at the first constant, and count six passes. -/
def pointers : List Instr := [.vg (.mov .rcx (.reg .rsp)), .lea .r9 (m .rdx 32), .vg (.mov32 .rax (.imm 6))]

def setup : List Instr := prologue ++ gather ++ pointers

/-- Between the loops: count the last two passes. -/
def middle : List Instr := [.vg (.mov32 .rax (.imm 2))]

/-- Add the chaining values, transpose back and store. -/
def scatter : List Instr :=
  (List.range 8).map (fun i => vload .vpaddd (y (8 + i)) (y (8 + i)) (m .rsp (2048 + 32 * i))) ++
  transpose 8 0 ++ (List.range 8).map (fun j => store (m .rdi (32 * j)) (y j))

/-- Clear the upper halves and restore RSP. -/
def epilogue : List Instr := [.vg (.vop .vzeroupper), .movRsp .r11]

def finish : List Instr := scatter ++ epilogue

def prog : Prog isa :=
  .seq (.block setup) <| .seq (.loop (.block expand) (.vg .ne)) <|
  .seq (.block middle) <| .seq (.loop (.block consume) (.vg .ne)) <| .block finish

end Rind.X86_64.Sha256x8
