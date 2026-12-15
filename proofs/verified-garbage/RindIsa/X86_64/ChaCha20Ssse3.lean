-- Copyright 2016 The OpenSSL Project Authors. All Rights Reserved.
-- SPDX-License-Identifier: Apache-2.0

module
public import RindIsa.X86_64
@[expose] public section

/-! The Linux implementation of aws-lc's four-way SSSE3 ChaCha20. -/

namespace Rind.X86_64.ChaCha20Ssse3

open VG VG.X86_64

/-- XOR the next input and keystream bytes, store their XOR, and advance. -/
def tailStep : List Instr :=
  [.vg (.movzx8 .rax { base := .rsi, index := some .r10 }),
   .vg (.movzx8 .rcx { base := .rsp, index := some .r10 }),
   .lea .r10 { base := .r10, disp := 1 },
   .vg (.alu32 .xor .rax (.reg .rcx)),
   .vg (.store8 { base := .rdi, index := some .r10, disp := -1 } .rax),
   .dec .rdx]

/-- The loop at `.Lchacha_oop_tail4x`, up to the stack restoration. -/
def tail : Prog isa := .loop (.block tailStep) (.vg .ne)

/-- The first 48 bytes of ROT16 are the two PSHUFB masks and the ChaCha constant. -/
def rot16 : List (BitVec 64) :=
  [0x0504070601000302, 0x0d0c0f0e09080b0a, 0x0605040702010003, 0x0e0d0c0f0a09080b,
   0x3320646e61707865, 0x6b20657479622d32]

/-- ZERO through the increment for the next group of four blocks. -/
def zero : List (BitVec 64) :=
  [0, 0, 1, 0, 0x0000000100000000, 0x0000000300000002, 0x0000000400000004, 0x0000000400000004]

def rotName := "rot16"
def zeroName := "zero"

def m (base : Reg) (disp : Int) : MemOp := { base, disp }
def x (op : XOp) : Instr := .vg (.xop op)
def bin (op : XBinOp) (d s : XReg) : Instr := x (.bin op d s)

/-- Four copies of each word, both in registers and saved for feed-forward. -/
def splat (a b c d : XReg) (r : Reg) (off : Int) : List Instr :=
  [x (.pshufd a d 0), x (.pshufd b d 0x55), .movdqaStore (m r off) a,
   x (.pshufd c d 0xaa), .movdqaStore (m r (off + 16)) b,
   x (.pshufd d d 0xff), .movdqaStore (m r (off + 32)) c, .movdqaStore (m r (off + 48)) d]

def prologue : List Instr := [.vg (.mov .r9 (.reg .rsp)), .aluRsp .sub 328]

def fetch : List Instr :=
  [.xload .movdqa .xmm11 (.sym ⟨rotName, 32⟩),
   .vg (.movdquLoad .xmm15 (m .rcx 0)), .vg (.movdquLoad .xmm7 (m .rcx 16)),
   .vg (.movdquLoad .xmm3 (m .r8 0)), .lea .rcx (m .rsp 256),
   .leaSym .r10 ⟨rotName, 0⟩, .leaSym .r11 ⟨rotName, 16⟩]

def spread : List Instr :=
  splat .xmm8 .xmm9 .xmm10 .xmm11 .rsp 64 ++
  splat .xmm12 .xmm13 .xmm14 .xmm15 .rcx (-128) ++
  splat .xmm4 .xmm5 .xmm6 .xmm7 .rcx (-64) ++
  [x (.pshufd .xmm0 .xmm3 0), x (.pshufd .xmm1 .xmm3 0x55),
   .xload .paddd .xmm0 (.sym ⟨zeroName, 32⟩),
   x (.pshufd .xmm2 .xmm3 0xaa), .movdqaStore (m .rcx 16) .xmm1,
   x (.pshufd .xmm3 .xmm3 0xff), .movdqaStore (m .rcx 32) .xmm2, .movdqaStore (m .rcx 48) .xmm3]

/-- Save RSP, allocate scratch and form the first four initial states. -/
def init : List Instr := prologue ++ fetch ++ spread

/-- Subsequent groups advance the four saved counters by four. -/
def reload : List Instr :=
  [.movdqaLoad .xmm8 (m .rsp 64), .movdqaLoad .xmm9 (m .rsp 80),
   .movdqaLoad .xmm10 (m .rsp 96), .movdqaLoad .xmm11 (m .rsp 112),
   .movdqaLoad .xmm12 (m .rcx (-128)), .movdqaLoad .xmm13 (m .rcx (-112)),
   .movdqaLoad .xmm14 (m .rcx (-96)), .movdqaLoad .xmm15 (m .rcx (-80)),
   .movdqaLoad .xmm4 (m .rcx (-64)), .movdqaLoad .xmm5 (m .rcx (-48)),
   .movdqaLoad .xmm6 (m .rcx (-32)), .movdqaLoad .xmm7 (m .rcx (-16)),
   .movdqaLoad .xmm0 (m .rcx 0), .movdqaLoad .xmm1 (m .rcx 16),
   .movdqaLoad .xmm2 (m .rcx 32), .movdqaLoad .xmm3 (m .rcx 48),
   .xload .paddd .xmm0 (.sym ⟨zeroName, 48⟩)]

/-- Spill two words to free the shuffle mask and shift scratch registers. -/
def enter : List Instr :=
  [.movdqaStore (m .rsp 32) .xmm6, .movdqaStore (m .rsp 48) .xmm7,
   .movdqaLoad .xmm7 (m .r10 0), .vg (.mov32 .rax (.imm 10)),
   .movdqaStore (m .rcx 0) .xmm0, .jmpAlign 32]

/-- Two interleaved quarter rounds. XMM4 and XMM5 hold the two C words. -/
def pair (a a' b b' d d' : XReg) : List Instr :=
  [bin .paddd a b, bin .paddd a' b', bin .pxor d a, bin .pxor d' a',
   bin .pshufb d .xmm7, bin .pshufb d' .xmm7,
   bin .paddd .xmm4 d, bin .paddd .xmm5 d', bin .pxor b .xmm4, bin .pxor b' .xmm5,
   bin .movdqa .xmm6 b, x (.shift .pslld b 12), x (.shift .psrld .xmm6 20),
   bin .movdqa .xmm7 b', x (.shift .pslld b' 12), bin .por b .xmm6,
   x (.shift .psrld .xmm7 20), .movdqaLoad .xmm6 (m .r11 0), bin .por b' .xmm7,
   bin .paddd a b, bin .paddd a' b', bin .pxor d a, bin .pxor d' a',
   bin .pshufb d .xmm6, bin .pshufb d' .xmm6,
   bin .paddd .xmm4 d, bin .paddd .xmm5 d', bin .pxor b .xmm4, bin .pxor b' .xmm5,
   bin .movdqa .xmm7 b, x (.shift .pslld b 7), x (.shift .psrld .xmm7 25),
   bin .movdqa .xmm6 b', x (.shift .pslld b' 7), bin .por b .xmm7,
   x (.shift .psrld .xmm6 25), .movdqaLoad .xmm7 (m .r10 0), bin .por b' .xmm6]

def swapC (save load : Int) : List Instr :=
  [.movdqaStore (m .rsp save) .xmm4, .movdqaStore (m .rsp (save + 16)) .xmm5,
   .movdqaLoad .xmm4 (m .rsp load), .movdqaLoad .xmm5 (m .rsp (load + 16))]

/-- Four column quarter rounds followed by four diagonal quarter rounds. -/
def doubleRound : List Instr :=
  pair .xmm8 .xmm9 .xmm12 .xmm13 .xmm0 .xmm1 ++ swapC 0 32 ++
  pair .xmm10 .xmm11 .xmm14 .xmm15 .xmm2 .xmm3 ++
  pair .xmm8 .xmm9 .xmm13 .xmm14 .xmm3 .xmm0 ++ swapC 32 0 ++
  pair .xmm10 .xmm11 .xmm15 .xmm12 .xmm1 .xmm2 ++ [.dec32 .rax]

def addRow (a b c d : XReg) (r : Reg) (off : Int) : List Instr :=
  [.xload .paddd a (.op (m r off)), .xload .paddd b (.op (m r (off + 16))),
   .xload .paddd c (.op (m r (off + 32))), .xload .paddd d (.op (m r (off + 48)))]

/-- From four words across blocks to four blocks' rows, in a, b, t, d. -/
def transpose (a b c d t : XReg) : List Instr :=
  [bin .movdqa t a, bin .punpckldq a b, bin .movdqa .xmm7 c, bin .punpckldq c d,
   bin .punpckhdq t b, bin .punpckhdq .xmm7 d, bin .movdqa b a, bin .punpcklqdq a c,
   bin .movdqa d t, bin .punpcklqdq t .xmm7, bin .punpckhqdq b c, bin .punpckhqdq d .xmm7]

def cmpLen (n : BitVec 32) : Instr := .vg (.alu .cmp .rdx (.imm n))

/-- Feed forward, saving each block's first row on the stack. -/
def finish : List Instr :=
  addRow .xmm8 .xmm9 .xmm10 .xmm11 .rsp 64 ++ transpose .xmm8 .xmm9 .xmm10 .xmm11 .xmm6 ++
  addRow .xmm12 .xmm13 .xmm14 .xmm15 .rcx (-128) ++
  [.movdqaStore (m .rsp 0) .xmm8, .movdqaStore (m .rsp 16) .xmm9,
   .movdqaLoad .xmm8 (m .rsp 32), .movdqaLoad .xmm9 (m .rsp 48)] ++
  transpose .xmm12 .xmm13 .xmm14 .xmm15 .xmm10 ++
  addRow .xmm4 .xmm5 .xmm8 .xmm9 .rcx (-64) ++
  [.movdqaStore (m .rsp 32) .xmm6, .movdqaStore (m .rsp 48) .xmm11] ++
  transpose .xmm4 .xmm5 .xmm8 .xmm9 .xmm14 ++
  addRow .xmm0 .xmm1 .xmm2 .xmm3 .rcx 0 ++ transpose .xmm0 .xmm1 .xmm2 .xmm3 .xmm8 ++
  [cmpLen 256]

def load (r : XReg) (off : Int) : Instr := .vg (.movdquLoad r (m .rsi off))
def store (r : XReg) (off : Int) : Instr := .vg (.movdquStore (m .rdi off) r)
def advance (r : Reg) (n : Int) : Instr := .lea r (m r n)

def xorBlock (off : Int) (b c d : XReg) : List Instr :=
  [.xload .pxor .xmm6 (.op (m .rsp off)), bin .pxor .xmm11 b, bin .pxor .xmm2 c, bin .pxor .xmm7 d]

def writeBlock (off : Int) : List Instr :=
  [store .xmm6 off, store .xmm11 (off + 16), store .xmm2 (off + 32), store .xmm7 (off + 48)]

/-- Store the current block while loading the next, advancing RSI when
another pair follows and RDI after each pair. -/
def nextBlock (more : Bool) : List Instr :=
  [store .xmm6 0, load .xmm6 64, store .xmm11 16, load .xmm11 80,
   store .xmm2 32, load .xmm2 96, store .xmm7 48, load .xmm7 112] ++
  (if more then [advance .rsi 128] else [])

def loads := [load .xmm6 0, load .xmm11 16, load .xmm2 32, load .xmm7 48]

def first : List Instr := loads ++ xorBlock 0 .xmm12 .xmm4 .xmm0

def second (more : Bool) : List Instr :=
  first ++ nextBlock more ++ xorBlock 16 .xmm13 .xmm5 .xmm1

/-- In the second exchange RSI has already advanced to the next pair.
RDI catches up just before the final load. -/
def exchange (odd : Bool) : List Instr :=
  if odd then
    [store .xmm6 64, load .xmm6 0, store .xmm11 80, load .xmm11 16,
     store .xmm2 96, load .xmm2 32, store .xmm7 112, advance .rdi 128, load .xmm7 48]
  else nextBlock false

def third : List Instr :=
  second true ++ exchange true ++ xorBlock 32 .xmm10 .xmm14 .xmm8

def full : List Instr :=
  third ++ nextBlock true ++ xorBlock 48 .xmm15 .xmm9 .xmm3 ++ writeBlock 64 ++
  [advance .rdi 128, .vg (.alu .sub .rdx (.imm 256))]

/-- Move the next keystream block to RSP and point at the remaining bytes. -/
def prepare (slot stepBytes : Int) (n : BitVec 32) (b c d : XReg) : List Instr :=
  [.movdqaLoad .xmm6 (m .rsp slot), advance .rsi stepBytes, .vg (.alu .xor .r10 (.reg .r10)),
   .movdqaStore (m .rsp 0) .xmm6, .movdqaStore (m .rsp 16) b, advance .rdi stepBytes,
   .movdqaStore (m .rsp 32) c, .vg (.alu .sub .rdx (.imm n)), .movdqaStore (m .rsp 48) d]

/- The first iteration skips the reload and all four exits share the byte
loop. VG's structured loops handle the double rounds and the byte loop.
The other branches connect these pieces directly, without duplicating
code or introducing a branch absent from the leakage trace. -/

inductive Label
  | start | outer | core | group | test3 | test2 | test1 | short
  | one | after1 | two | after2 | three | after3 | bytes | done
  deriving DecidableEq, Repr

/-- Section offsets, checked during layout against the encoded lengths. -/
def Label.pc : Label → Nat
  | .start => 0 | .outer => 0x100 | .core => 0x163 | .group => 0x625
  | .test3 => 0x745 | .test2 => 0x752 | .test1 => 0x75f | .short => 0x765
  | .one => 0x780 | .after1 => 0x7c0 | .two => 0x800 | .after2 => 0x87d
  | .three => 0x8c0 | .after3 => 0x984 | .bytes => 0x9b5 | .done => 0x9cf

def order : List Label :=
  [.start, .outer, .core, .group, .test3, .test2, .test1, .short,
   .one, .after1, .two, .after2, .three, .after3, .bytes, .done]

theorem mem_order (l : Label) : l ∈ order := by cases l <;> decide

inductive Exit
  | go (dst : Label)
  | branch (c : Cond) (taken other : Label)
  | ret

def piece : Label → Prog isa × Exit
  | .start => (.block init, .go .core)
  | .outer => (.block reload, .go .core)
  | .core => (.seq (.block enter) (.seq (.loop (.block doubleRound) (.vg .ne)) (.block finish)),
              .branch (.vg .b) .test3 .group)
  | .group => (.block full, .branch (.vg .ne) .outer .done)
  | .test3 => (.block [cmpLen 192], .branch (.vg .ae) .three .test2)
  | .test2 => (.block [cmpLen 128], .branch (.vg .ae) .two .test1)
  | .test1 => (.block [cmpLen 64], .branch (.vg .ae) .one .short)
  | .short => (.block [.vg (.alu .xor .r10 (.reg .r10)), .movdqaStore (m .rsp 16) .xmm12,
                 .movdqaStore (m .rsp 32) .xmm4, .movdqaStore (m .rsp 48) .xmm0], .go .bytes)
  | .one => (.block (first ++ writeBlock 0), .branch (.vg .e) .done .after1)
  | .after1 => (.block (prepare 16 64 64 .xmm13 .xmm5 .xmm1), .go .bytes)
  | .two => (.block (second false ++ writeBlock 64), .branch (.vg .e) .done .after2)
  | .after2 => (.block (prepare 32 128 128 .xmm10 .xmm14 .xmm8), .go .bytes)
  | .three => (.block (third ++ writeBlock 0), .branch (.vg .e) .done .after3)
  | .after3 => (.block (prepare 48 64 192 .xmm15 .xmm9 .xmm3), .go .bytes)
  | .bytes => (tail, .go .done)
  | .done => (.block [.leaRsp (m .r9 0)], .ret)

/-- An edge to the very next instruction needs no jump. -/
def goBytes (o : Nat) (dst : Label) : List Nat :=
  if o = dst.pc then [] else jmp o dst.pc

def Exit.encode (o : Nat) : Exit → Option (List Nat)
  | .go dst => some (goBytes o dst)
  | .branch c t f => do
    let j ← jcc c o t.pc
    return j ++ goBytes (o + j.length) f
  | .ret => some repRet

/-- Check every label's actual position, including the NOPs before aligned
targets. The branch destinations come from the same edges as execution. -/
def code : Option (List Nat × List Reloc) :=
  order.foldlM (init := ([], [])) fun (bs, rs) l => do
    let pad := match l with
      | .outer | .one | .two | .three => padding (padLen 32 bs.length)
      | _ => []
    guard (bs.length + pad.length = l.pc)
    let (body, exit) := piece l
    let (text, relocs) ← layout body l.pc
    let jumps ← exit.encode (l.pc + text.length)
    return (bs ++ pad ++ text ++ jumps, rs ++ relocs)

/-- The conditional branch contributes its direction, the fixed jumps
contribute no data-dependent observation. REP RET follows the last piece. -/
def Exit.next (s : State) : Exit → Option (List Leak × Option Label)
  | .go dst => some ([], some dst)
  | .branch c t f => (isa.eval c s).map fun b => ([.branch b], some (if b then t else f))
  | .ret => some ([], none)

/-- Execution through stack restoration, just before REP RET. -/
inductive Run : Option Label → State → List Leak → State → Prop
  | stop {s} : Run none s [] s
  | step {l s u v t b rest dst} :
      Exec isa (piece l).1 s t u → (piece l).2.next u = some (b, dst) →
      Run dst u rest v → Run (some l) s (t ++ b ++ rest) v

end Rind.X86_64.ChaCha20Ssse3
