module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import RindIsa.X86_64.Argon2Avx2
@[expose] public section

namespace Rind.X86_64.Argon2Ssse3
open VG VG.X86_64
open Argon2Avx2 (reg group mi smi rot24Name rot16Name resetIndex add cmp)

def x (o : XOp) : Rind.X86_64.Instr := .vg (.xop o)

def plus (a b t : XReg) : List XOp :=
  [.bin .movdqa t a, .bin .pmuludq t b, .bin .paddq a b, .bin .paddq t t, .bin .paddq a t]

def gb (a b c d t : XReg) : List XOp :=
  plus a b t ++ [.bin .pxor d a, .pshufd d d 177] ++
  plus c d t ++ [.bin .pxor b c, .bin .pshufb b .xmm10] ++
  plus a b t ++ [.bin .pxor d a, .bin .pshufb d .xmm11] ++
  plus c d t ++ [.bin .pxor b c, .bin .movdqa t b, .shift .psrlq t 63,
    .bin .paddq b b, .bin .pxor b t]

def align (a b : XReg) : List XOp :=
  [.bin .movdqa .xmm8 a, .palignr a b 8, .palignr b .xmm8 8]

def unalign (a b : XReg) : List XOp :=
  [.bin .movdqa .xmm8 a, .palignr .xmm8 b 8, .palignr b a 8,
   .bin .movdqa a b, .bin .movdqa b .xmm8]

def roundOps : List XOp :=
  gb .xmm0 .xmm2 .xmm4 .xmm6 .xmm8 ++ gb .xmm1 .xmm3 .xmm5 .xmm7 .xmm9 ++
  align .xmm2 .xmm3 ++ align .xmm6 .xmm7 ++
  gb .xmm0 .xmm3 .xmm5 .xmm6 .xmm8 ++ gb .xmm1 .xmm2 .xmm4 .xmm7 .xmm9 ++
  unalign .xmm2 .xmm3 ++ unalign .xmm6 .xmm7

def init : List Rind.X86_64.Instr :=
  [.push .rbp, .vg (.mov .rbp (.reg .rsp)), .aluRsp .and 0xffffffe0,
   .aluRsp .sub 2048, .xload .movdqa .xmm10 (.sym ⟨rot24Name, 0⟩),
   .xload .movdqa .xmm11 (.sym ⟨rot16Name, 0⟩)]

def fetch (col : Bool) (j : Fin 8) : List Rind.X86_64.Instr :=
  if col then [.movdqaLoad (reg j) (mi .rsp (16 * ((8 * j.val : Nat) : Int)))]
  else [.movdqaLoad (reg j) (mi .rsi (16 * (j.val : Int))),
    .xload .pxor (reg j) (smi .rdx (16 * (j.val : Int)))]

def save (xorDst : Bool) (j : Fin 8) : List Rind.X86_64.Instr :=
  let p := mi .rsp (16 * ((j.val + 64 : Nat) : Int))
  if xorDst then [x (.bin .movdqa .xmm8 (reg j)),
    .xload .pxor .xmm8 (smi .rdi (16 * (j.val : Int))), .movdqaStore p .xmm8]
  else [.movdqaStore p (reg j)]

def emit (col : Bool) (j : Fin 8) : List Rind.X86_64.Instr :=
  if col then [.xload .pxor (reg j) (smi .rsp (16 * ((8 * j.val + 64 : Nat) : Int))),
    .movdqaStore (mi .rdi (16 * ((8 * j.val : Nat) : Int))) (reg j)]
  else [.movdqaStore (mi .rsp (16 * (j.val : Int))) (reg j)]

def rowBody : Prog isa :=
  .seq (.block (group (fetch false) ++ [.vg (.alu .test .rcx (.reg .rcx))])) <|
  .seq (.ite (.vg .ne) (.block (group (save true))) (.block (group (save false)))) <|
  .seq (.block (roundOps.map x)) <|
  .block (group (emit false) ++ [add .rax 128, cmp .rax 1024])

def columnBody : Prog isa :=
  .seq (.block (group (fetch true))) <|
  .seq (.block (roundOps.map x)) <|
  .block (group (emit true) ++ [add .rax 16, cmp .rax 128])

def prog : Prog isa :=
  .seq (.block init) <|
  .seq (.block resetIndex) <|
  .seq (.loop rowBody (.vg .ne)) <|
  .seq (.block resetIndex) <|
  .seq (.loop columnBody (.vg .ne)) <|
  .block [.movRsp .rbp, .pop .rbp]

end Rind.X86_64.Argon2Ssse3
