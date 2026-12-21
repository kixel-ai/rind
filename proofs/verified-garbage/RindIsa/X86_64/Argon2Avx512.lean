module
public import RindIsa.X86_64
@[expose] public section

/-! The fixed-schedule AVX-512F Argon2id compression routine in
`low::x86_64::argon2_avx512`. The model follows the naked SysV body
instruction for instruction. -/

namespace Rind.X86_64.Argon2Avx512
open VG VG.X86_64

def mi (b : Reg) (d : Int) : MemOp := { base := b, index := some .rax, disp := d }
def z (o : ZOp) : Rind.X86_64.Instr := .vg (.zop o)
def add (r : Reg) (n : Int) : Rind.X86_64.Instr := .vg (.alu .add r (.imm n))
def cmp (r : Reg) (n : Int) : Rind.X86_64.Instr := .vg (.alu .cmp r (.imm n))

/-- One BlaMka G over eight quadword lanes, with `zmm9` as the product. -/
def gb (a b c d : XReg) : List ZOp :=
  [.zbin .vpmuludq .xmm9 a b, .zbin .vpaddq a a b, .zbin .vpaddq .xmm9 .xmm9 .xmm9,
   .zbin .vpaddq a a .xmm9, .zbin .vpxord d d a, .vprorq d d 32,
   .zbin .vpmuludq .xmm9 c d, .zbin .vpaddq c c d, .zbin .vpaddq .xmm9 .xmm9 .xmm9,
   .zbin .vpaddq c c .xmm9, .zbin .vpxord b b c, .vprorq b b 24,
   .zbin .vpmuludq .xmm9 a b, .zbin .vpaddq a a b, .zbin .vpaddq .xmm9 .xmm9 .xmm9,
   .zbin .vpaddq a a .xmm9, .zbin .vpxord d d a, .vprorq d d 16,
   .zbin .vpmuludq .xmm9 c d, .zbin .vpaddq c c d, .zbin .vpaddq .xmm9 .xmm9 .xmm9,
   .zbin .vpaddq c c .xmm9, .zbin .vpxord b b c, .vprorq b b 63]

def perm (r : XReg) (n : BitVec 8) : ZOp := .vpermq r r n

def round (a0 b0 c0 d0 a1 b1 c1 d1 : XReg) : List ZOp :=
  gb a0 b0 c0 d0 ++ gb a1 b1 c1 d1 ++
  [perm b0 57, perm b1 57, perm c0 78, perm c1 78, perm d0 147, perm d1 147] ++
  gb a0 b0 c0 d0 ++ gb a1 b1 c1 d1 ++
  [perm b0 147, perm b1 147, perm c0 78, perm c1 78, perm d0 57, perm d1 57]

/-- Exchange the low and high 256-bit halves of two registers. -/
def halves (a b : XReg) : List ZOp :=
  [.vshufi32x4 .xmm8 a b 68, .vshufi32x4 .xmm9 a b 238, .vmovdqa64 a .xmm8, .vmovdqa64 b .xmm9]

/-- Interleave the 128-bit lanes of two registers. -/
def quarters (a b : XReg) : List ZOp :=
  [.vshufi32x4 .xmm8 a b 68, .vshufi32x4 .xmm9 a b 238,
   .vshufi32x4 a .xmm8 .xmm8 216, .vshufi32x4 b .xmm9 .xmm9 216]

def unquarters (a b : XReg) : List ZOp :=
  [.vshufi32x4 .xmm8 a a 216, .vshufi32x4 .xmm9 b b 216,
   .vshufi32x4 a .xmm8 .xmm9 68, .vshufi32x4 b .xmm8 .xmm9 238]

def rows : List ZOp :=
  halves .xmm0 .xmm2 ++ halves .xmm1 .xmm3 ++ halves .xmm4 .xmm6 ++ halves .xmm5 .xmm7 ++
  round .xmm0 .xmm2 .xmm1 .xmm3 .xmm4 .xmm6 .xmm5 .xmm7 ++
  halves .xmm0 .xmm2 ++ halves .xmm1 .xmm3 ++ halves .xmm4 .xmm6 ++ halves .xmm5 .xmm7

def columns : List ZOp :=
  quarters .xmm0 .xmm1 ++ quarters .xmm2 .xmm3 ++ quarters .xmm4 .xmm5 ++ quarters .xmm6 .xmm7 ++
  round .xmm0 .xmm2 .xmm4 .xmm6 .xmm1 .xmm3 .xmm5 .xmm7 ++
  unquarters .xmm0 .xmm1 ++ unquarters .xmm2 .xmm3 ++ unquarters .xmm4 .xmm5 ++
  unquarters .xmm6 .xmm7

def init : List Rind.X86_64.Instr :=
  [.push .rbp, .vg (.mov .rbp (.reg .rsp)), .aluRsp .and 0xffffffc0, .aluRsp .sub 2048]

def resetIndex : List Rind.X86_64.Instr :=
  [.vg (.alu32 .xor .rax (.reg .rax))]

def reg (i : Fin 8) : XReg :=
  [.xmm0, .xmm1, .xmm2, .xmm3, .xmm4, .xmm5, .xmm6, .xmm7].getD i.val .xmm0

def group (f : Fin 8 → List Rind.X86_64.Instr) := (List.finRange 8).flatMap f

def vm (d : XReg) (b : Reg) (off : Int) : Rind.X86_64.Instr := .vg (.vmovdqu32Load d (mi b off))
def vs (b : Reg) (off : Int) (s : XReg) : Rind.X86_64.Instr := .vg (.vmovdqu32Store (mi b off) s)

/-- `vpxord` of `r` with the 64-byte vector `j` at `b`. -/
def xorMem (d r : XReg) (b : Reg) (j : Nat) : Rind.X86_64.Instr :=
  .zbinLoad .vpxord d r (mi b (64 * (j : Int)))

/-- The first pass reads eight contiguous vectors of both inputs; the second
reads one half of each of the eight rows. -/
def fetch (col : Bool) (j : Fin 8) : List Rind.X86_64.Instr :=
  if col then [vm (reg j) .rsp (64 * ((2 * j.val : Nat) : Int))]
  else [vm (reg j) .rsi (64 * (j.val : Int)), xorMem (reg j) (reg j) .rdx j.val]

def save (xorDst : Bool) (j : Fin 8) : List Rind.X86_64.Instr :=
  let off := 64 * ((j.val + 16 : Nat) : Int)
  if xorDst then [xorMem .xmm8 (reg j) .rdi j.val, vs .rsp off .xmm8]
  else [vs .rsp off (reg j)]

def emit (col : Bool) (j : Fin 8) : List Rind.X86_64.Instr :=
  if col then [xorMem (reg j) (reg j) .rsp (2 * j.val + 16),
    vs .rdi (64 * ((2 * j.val : Nat) : Int)) (reg j)]
  else [vs .rsp (64 * (j.val : Int)) (reg j)]

def rowBody : Prog isa :=
  .seq (.block (group (fetch false) ++ [.vg (.alu .test .rcx (.reg .rcx))])) <|
  .seq (.ite (.vg .ne) (.block (group (save true))) (.block (group (save false)))) <|
  .seq (.block (rows.map z)) <|
  .block (group (emit false) ++ [add .rax 512, cmp .rax 1024])

def columnBody : Prog isa :=
  .seq (.block (group (fetch true))) <|
  .seq (.block (columns.map z)) <|
  .block (group (emit true) ++ [add .rax 64, cmp .rax 128])

def prog : Prog isa :=
  .seq (.block init) <|
  .seq (.block resetIndex) <|
  .seq (.loop rowBody (.vg .ne)) <|
  .seq (.block resetIndex) <|
  .seq (.loop columnBody (.vg .ne)) <|
  .block [.vg (.vop .vzeroupper), .movRsp .rbp, .pop .rbp]

end Rind.X86_64.Argon2Avx512
