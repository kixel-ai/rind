module
public import RindIsa.X86_64
@[expose] public section

/-! The fixed-schedule AVX2 Argon2id compression routine in `low::x86_64::argon2`.
The model follows the naked SysV body instruction for instruction. -/

namespace Rind.X86_64.Argon2Avx2
open VG VG.X86_64

def rot24Name : String := "ROT24"
def rot16Name : String := "ROT16"
def rot24 : List (BitVec 64) := [0x0201000706050403, 0x0a09080f0e0d0c0b, 0x0201000706050403, 0x0a09080f0e0d0c0b]
def rot16 : List (BitVec 64) := [0x0100070605040302, 0x09080f0e0d0c0b0a, 0x0100070605040302, 0x09080f0e0d0c0b0a]

def mi (b : Reg) (d : Int) : MemOp := { base := b, index := some .rax, disp := d }
def smi (b : Reg) (d : Int) : Rind.X86_64.Mem := .op (mi b d)
def v (o : VOp) : Rind.X86_64.Instr := .vg (.vop o)
def vb (o : VBinOp) (d a b : XReg) : VOp := .vbin o .l256 d a b
def vm (d : XReg) (b : Reg) (off : Int) : Rind.X86_64.Instr := Rind.X86_64.Instr.vmovdqaLoad .l256 d (smi b off)
def vs (b : Reg) (off : Int) (s : XReg) : Rind.X86_64.Instr := Rind.X86_64.Instr.vmovdqaStore .l256 (mi b off) s
def add (r : Reg) (n : Int) : Rind.X86_64.Instr := .vg (.alu .add r (.imm n))
def cmp (r : Reg) (n : Int) : Rind.X86_64.Instr := .vg (.alu .cmp r (.imm n))

def gb (a b c d : XReg) : List VOp :=
  [vb .vpmuludq .xmm9 a b, vb .vpaddq a a b, vb .vpaddq .xmm9 .xmm9 .xmm9,
   vb .vpaddq a .xmm9 a, vb .vpxor d d a, .vpshufd .l256 d d 177,
   vb .vpmuludq .xmm9 c d, vb .vpaddq c c d, vb .vpaddq .xmm9 .xmm9 .xmm9,
   vb .vpaddq c .xmm9 c, vb .vpxor b b c, vb .vpshufb b b .xmm10,
   vb .vpmuludq .xmm9 a b, vb .vpaddq a a b, vb .vpaddq .xmm9 .xmm9 .xmm9,
   vb .vpaddq a .xmm9 a, vb .vpxor d d a, vb .vpshufb d d .xmm11,
   vb .vpmuludq .xmm9 c d, vb .vpaddq c c d, vb .vpaddq .xmm9 .xmm9 .xmm9,
   vb .vpaddq c .xmm9 c, vb .vpxor b b c, .vshift .psrlq .l256 .xmm8 b 63,
   vb .vpaddq b b b, vb .vpxor b .xmm8 b]

def perm (r : XReg) (n : BitVec 8) : VOp := .vpermq r r n
def rows : List VOp :=
  gb .xmm0 .xmm1 .xmm2 .xmm3 ++ gb .xmm4 .xmm5 .xmm6 .xmm7 ++
  [perm .xmm1 57, perm .xmm2 78, perm .xmm3 147,
   perm .xmm5 57, perm .xmm6 78, perm .xmm7 147] ++
  gb .xmm0 .xmm1 .xmm2 .xmm3 ++ gb .xmm4 .xmm5 .xmm6 .xmm7 ++
  [perm .xmm1 147, perm .xmm2 78, perm .xmm3 57,
   perm .xmm5 147, perm .xmm6 78, perm .xmm7 57]

def blend (x y : XReg) (mask : BitVec 8) (out : XReg) : List VOp :=
  [.vpblendd .l256 out x y mask, perm out 177]
def columns : List VOp :=
  gb .xmm0 .xmm2 .xmm4 .xmm6 ++ gb .xmm1 .xmm3 .xmm5 .xmm7 ++
  [.vmovdqa .l256 .xmm8 .xmm2, .vmovdqa .l256 .xmm9 .xmm3] ++
  blend .xmm8 .xmm9 0x33 .xmm2 ++ blend .xmm8 .xmm9 0xcc .xmm3 ++
  [.vmovdqa .l256 .xmm8 .xmm4, .vmovdqa .l256 .xmm4 .xmm5,
   .vmovdqa .l256 .xmm5 .xmm8, .vmovdqa .l256 .xmm8 .xmm6,
   .vmovdqa .l256 .xmm9 .xmm7] ++
  blend .xmm8 .xmm9 0xcc .xmm6 ++ blend .xmm8 .xmm9 0x33 .xmm7 ++
  gb .xmm0 .xmm2 .xmm4 .xmm6 ++ gb .xmm1 .xmm3 .xmm5 .xmm7 ++
  [.vmovdqa .l256 .xmm8 .xmm2, .vmovdqa .l256 .xmm9 .xmm3] ++
  blend .xmm8 .xmm9 0xcc .xmm2 ++ blend .xmm8 .xmm9 0x33 .xmm3 ++
  [.vmovdqa .l256 .xmm8 .xmm4, .vmovdqa .l256 .xmm4 .xmm5,
   .vmovdqa .l256 .xmm5 .xmm8, .vmovdqa .l256 .xmm8 .xmm6,
   .vmovdqa .l256 .xmm9 .xmm7] ++
  blend .xmm8 .xmm9 0x33 .xmm6 ++ blend .xmm8 .xmm9 0xcc .xmm7

def init : List Rind.X86_64.Instr :=
  [.push .rbp, .vg (.mov .rbp (.reg .rsp)), .aluRsp .and 0xffffffe0,
   .aluRsp .sub 2048,
   Rind.X86_64.Instr.vmovdqaLoad .l256 .xmm10 (.sym ⟨rot24Name, 0⟩),
   Rind.X86_64.Instr.vmovdqaLoad .l256 .xmm11 (.sym ⟨rot16Name, 0⟩)]

def resetIndex : List Rind.X86_64.Instr :=
  [.vg (.alu32 .xor .rax (.reg .rax))]

def reg (i : Fin 8) : XReg :=
  [.xmm0, .xmm1, .xmm2, .xmm3, .xmm4, .xmm5, .xmm6, .xmm7].getD i.val .xmm0

def group (f : Fin 8 → List Rind.X86_64.Instr) := (List.finRange 8).flatMap f

def xorMem (d r : XReg) (b : Reg) (j : Nat) : Rind.X86_64.Instr :=
  .vg (.vbinLoad .vpxor .l256 d r (mi b (32 * (j : Int))))

def fetch (col : Bool) (j : Fin 8) : List Rind.X86_64.Instr :=
  if col then [vm (reg j) .rsp (32 * ((4 * j.val : Nat) : Int))]
  else [vm (reg j) .rsi (32 * (j.val : Int)), xorMem (reg j) (reg j) .rdx j.val]

def save (xorDst : Bool) (j : Fin 8) : List Rind.X86_64.Instr :=
  let off := 32 * ((j.val + 32 : Nat) : Int)
  if xorDst then [xorMem .xmm8 (reg j) .rdi j.val, vs .rsp off .xmm8]
  else [vs .rsp off (reg j)]

def emit (col : Bool) (j : Fin 8) : List Rind.X86_64.Instr :=
  if col then [xorMem (reg j) (reg j) .rsp (4 * j.val + 32),
    vs .rdi (32 * ((4 * j.val : Nat) : Int)) (reg j)]
  else [vs .rsp (32 * (j.val : Int)) (reg j)]

def rowBody : Prog isa :=
  .seq (.block (group (fetch false) ++ [.vg (.alu .test .rcx (.reg .rcx))])) <|
  .seq (.ite (.vg .ne) (.block (group (save true))) (.block (group (save false)))) <|
  .seq (.block (rows.map v)) <|
  .block (group (emit false) ++ [add .rax 256, cmp .rax 1024])

def columnBody : Prog isa :=
  .seq (.block (group (fetch true))) <|
  .seq (.block (columns.map v)) <|
  .block (group (emit true) ++ [add .rax 32, cmp .rax 128])

def prog : Prog isa :=
  .seq (.block init) <|
  .seq (.block resetIndex) <|
  .seq (.loop rowBody (.vg .ne)) <|
  .seq (.block resetIndex) <|
  .seq (.loop columnBody (.vg .ne)) <|
  .block [v .vzeroupper, .movRsp .rbp, .pop .rbp]

end Rind.X86_64.Argon2Avx2
