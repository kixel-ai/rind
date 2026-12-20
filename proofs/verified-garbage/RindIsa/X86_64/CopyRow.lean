module
public import RindIsa.X86_64
@[expose] public section

/-! SysV copy_row_avx2. RDI, RSI, RDX and RCX give the output, table,
height and width. R8 and the table contents are secret. The two stack
slots save the selector and output pointer through the scalar loop. -/
namespace Rind.X86_64.CopyRow
open VG VG.X86_64

def indexed (r : Reg) (d : Int := 0) : MemOp :=
  { base := r, index := some .r9, scale := 8, disp := d }

def savedOut : Instr := .vg (.mov .rax (.mem { base := .rsp, disp := 8 }))

def setup : Prog isa := .block [
  .vg (.mov .rax (.imm 1)), .vg (.vop (.vmovq .xmm8 .rax)),
  .vg (.vop (.vpbroadcastq .l256 .xmm8 .xmm8)),
  .vg (.vmovqLoad .xmm4 { base := .rsp }),
  .vg (.vop (.vpbroadcastq .l256 .xmm4 .xmm4))]

def clear (r : XReg) (l : VLen := .l256) : Instr := .vg (.vop (.vbin .vpxor l r r r))

def zeros (wide : Bool) : Prog isa := .block (
  [clear .xmm0, clear .xmm1, clear .xmm2, clear .xmm3] ++
  if wide then [clear .xmm9 .l128] else [])

def counter : Prog isa := .block [
  .vg (.alu .xor .rax (.reg .rax)), .vg (.vop (.vmovq .xmm5 .rax)),
  .vg (.vop (.vpbroadcastq .l256 .xmm5 .xmm5))]

def advance : Instr := .lea .r11 { base := .r11, index := some .rcx, scale := 8 }

def accumulate (r : XReg) (d : Int) (l : VLen := .l256) : Prog isa := .block [
  .vg (.vmovdquLoad l .xmm7 { base := .r11, disp := d }),
  .vg (.vop (.vbin .vpand l .xmm7 .xmm7 .xmm6)),
  .vg (.vop (.vbin .vpor l r r .xmm7))]

def vector (wide : Bool) : Prog isa :=
  .seq (.block [.vpcmpeqq .xmm6 .xmm4 .xmm5]) <|
  .seq (accumulate .xmm0 0) <| .seq (accumulate .xmm1 32) <|
  .seq (accumulate .xmm2 64) <| .seq (accumulate .xmm3 96) <|
  .seq (if wide then accumulate .xmm9 128 .l128 else .block []) <|
  .block [advance, .inc .r10, .vg (.vop (.vbin .vpaddq .l256 .xmm5 .xmm5 .xmm8))]

def scalar : Prog isa := .block [
  .vg (.alu .xor .rax (.reg .rax)), .vg (.alu .cmp .r10 (.mem { base := .rsp })),
  .vg (.cmov .e .rax (.mem { base := .r11 })),
  .vg (.mov .r8 (.mem { base := .rsp, disp := 8 })), .orMem (indexed .r8) .rax,
  advance, .inc .r10]

def scan (test body : Prog isa) (exit again : VG.X86_64.Cond) : Prog isa :=
  .seq test (.ite (.vg exit) (.block []) (.loop (.seq body test) (.vg again)))

def rows (body : Prog isa) : Prog isa :=
  scan (.block [.vg (.alu .cmp .r10 (.reg .rdx))]) body .ae .b

def output (wide : Bool) (d : Int) : MemOp :=
  if wide then { base := .rax, disp := d } else indexed .rax d

def stores (wide : Bool) : Prog isa :=
  .seq (.block [savedOut]) <|
  .seq (.block [.vg (.vmovdquStore .l256 (output wide 0) .xmm0)]) <|
  .seq (.block [.vg (.vmovdquStore .l256 (output wide 32) .xmm1)]) <|
  .seq (.block [.vg (.vmovdquStore .l256 (output wide 64) .xmm2)]) <|
  .seq (.block [.vg (.vmovdquStore .l256 (output wide 96) .xmm3)]) <|
  if wide then .block [.vg (.vmovdquStore .l128 (output true 128) .xmm9)]
  else .block [.vg (.alu .add .r9 (.imm 16))]

def startRow : Prog isa := .block [.lea .r11 (indexed .rsi), .vg (.alu .xor .r10 (.reg .r10))]

def block16 : Prog isa :=
  .seq (zeros false) <| .seq counter <| .seq startRow <| .seq (rows (vector false)) (stores false)

def blocks : Prog isa :=
  scan (.block [.vg (.mov .rax (.reg .rcx)), .vg (.alu .sub .rax (.reg .r9)),
    .vg (.alu .cmp .rax (.imm 16))]) block16 .b .ae

def tail : Prog isa :=
  scan (.block [.vg (.alu .cmp .r9 (.reg .rcx))])
    (.seq (.block [savedOut, .storeImm (indexed .rax) 0]) <| .seq startRow <|
      .seq (rows scalar) (.block [.inc .r9])) .ae .b

def generic : Prog isa :=
  .seq (.seq setup (.seq (.block [.vg (.alu .xor .r9 (.reg .r9))]) blocks)) tail

def width18 : Prog isa :=
  .seq (zeros true) <| .seq setup <| .seq counter <|
  .seq (.block [.vg (.alu .xor .r10 (.reg .r10)), .vg (.mov .r11 (.reg .rsi))]) <|
  .seq (rows (vector true)) (stores true)

def enter : Prog isa := .block [.push .rdi, .push .r8, .vg (.alu .cmp .rcx (.imm 18))]
def leave : Prog isa := .block [.pop .r8, .pop .rdi, .vg (.vop .vzeroupper)]
def prog : Prog isa := .seq enter (.seq (.ite (.vg .e) width18 generic) leave)

end Rind.X86_64.CopyRow
