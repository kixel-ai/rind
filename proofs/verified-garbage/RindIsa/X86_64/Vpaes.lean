-- Copyright 2011-2016 The OpenSSL Project Authors. All Rights Reserved.
-- SPDX-License-Identifier: Apache-2.0

module
public import RindIsa.X86_64
meta import RindIsa.X86_64
@[expose] public section

/-! aws-lc's `crypto/fipsmodule/aes/asm/vpaes-x86_64.pl`, in the order of
rind's imported code. A call names its Rust symbol and runs the helper's
actual body. The helpers share registers outside the C calling convention. -/

namespace Rind.X86_64.Vpaes
open VG VG.X86_64

def m (b : Reg) (d : Int) : MemOp := { base := b, disp := d }

def x (op : XBinOp) (d r : XReg) : Instr := .vg (.xop (.bin op d r))

def indexed (b i : Reg) (d : Int) : MemOp := { base := b, index := some i, scale := 1, disp := d }

def call (name : String) (body : Prog isa) : Prog isa :=
  .call ("rind_low::low::x86_64::vpaes_x86_64::" ++ name) body

def constsName : String := "vpaes_consts"

/-- All 832 bytes of VPAES_CONSTS in little-endian words. -/
def consts : List (BitVec 64) :=
  [0x0E05060F0D080180, 0x040703090A0B0C02,
   0x01040A060F0B0780, 0x030D0E0C02050809,
   0x0F0F0F0F0F0F0F0F, 0x0F0F0F0F0F0F0F0F,
   0xC2B2E8985A2A7000, 0xCABAE09052227808,
   0x4C01307D317C4D00, 0xCD80B1FCB0FDCC81,
   0xB19BE18FCB503E00, 0xA5DF7A6E142AF544,
   0x3618D415FAE22300, 0x3BF7CCC10D2ED9EF,
   0xE27A93C60B712400, 0x5EB7E955BC982FCD,
   0x69EB88400AE12900, 0xC2A163C8AB82234A,
   0xD0D26D176FBDC700, 0x15AABF7AC502A878,
   0xCFE474A55FBB6A00, 0x8E1E90D1412B35FA,
   0x0407060500030201, 0x0C0F0E0D080B0A09,
   0x080B0A0904070605, 0x000302010C0F0E0D,
   0x0C0F0E0D080B0A09, 0x0407060500030201,
   0x000302010C0F0E0D, 0x080B0A0904070605,
   0x0605040702010003, 0x0E0D0C0F0A09080B,
   0x020100030E0D0C0F, 0x0A09080B06050407,
   0x0E0D0C0F0A09080B, 0x0605040702010003,
   0x0A09080B06050407, 0x020100030E0D0C0F,
   0x0706050403020100, 0x0F0E0D0C0B0A0908,
   0x030E09040F0A0500, 0x0B06010C07020D08,
   0x0F060D040B020900, 0x070E050C030A0108,
   0x0B0E0104070A0D00, 0x0306090C0F020508,
   0x1F8391B9AF9DEEB6, 0x702A98084D7C7D81,
   0x5B5B5B5B5B5B5B5B, 0x5B5B5B5B5B5B5B5B,
   0xFF9F4929D6B66000, 0xF7974121DEBE6808,
   0x01EDBD5150BCEC00, 0xE10D5DB1B05C0CE0,
   0x07E4A34047A4E300, 0x1DFEB95A5DBEF91A,
   0x5F36B5DC83EA6900, 0x2841C2ABF49D1E77,
   0xFEB91A5DA3E44700, 0x0740E3A45A1DBEF9,
   0x41C277F4B5368300, 0x5FDC69EAAB289D1E,
   0x9A4FCA1F8550D500, 0x03D653861CC94C99,
   0x115BEDA7B6FC4A00, 0xD993256F7E3482C8,
   0xD5031CCA1FC9D600, 0x53859A4C994F5086,
   0xA23196054FDC7BE8, 0xCD5EF96A20B31487,
   0xB6116FC87ED9A700, 0x4AED933482255BFC,
   0x4576516227143300, 0x8BB89FACE9DAFDCE,
   0x0F505B040B545F00, 0x154A411E114E451A,
   0x86E383E660056500, 0x12771772F491F194,
   0x851C03539A86D600, 0xCAD51F504F994CC9,
   0xC03B1789ECD74900, 0x725E2C9EB2FBA565,
   0x7D57CCDFE6B1A200, 0xF56E9B13882A4439,
   0x3CE2FAF724C6CB00, 0x2931180D15DEEFD3,
   0xD022649296B44200, 0x602646F6B0F2D404,
   0xC19498A6CD596700, 0xF3FF0C3E3255AA6B,
   0x46F2929626D4D000, 0x2242600464B4F6B0,
   0x0C55A6CDFFAAC100, 0x9467F36B98593E32,
   0x1387EA537EF94000, 0xC7AA6DB9D4943E2D,
   0x12D7560F93441D00, 0xCA4B8159D8C58E9C,
   0x0706050403020100, 0x0c0d0e0f0b0a0908,
   0x0000000000000000, 0x0000000100000000,
   0x0000000000000000, 0x0000000200000000]

/-- Load the nibble mask and permutation tables into XMM9–15. -/
def preheat : Prog isa :=
  .block [.leaSym .r10 ⟨constsName, 32⟩,
   .movdqaLoad .xmm10 (m .r10 (-32)),
   .movdqaLoad .xmm11 (m .r10 (-16)),
   .movdqaLoad .xmm9 (m .r10 0),
   .movdqaLoad .xmm13 (m .r10 48),
   .movdqaLoad .xmm12 (m .r10 64),
   .movdqaLoad .xmm15 (m .r10 80),
   .movdqaLoad .xmm14 (m .r10 96)]

/-- Transform XMM0 with the two tables at R11. -/
def scheduleTransform : Prog isa :=
  .block [x .movdqa .xmm1 .xmm9,
   x .pandn .xmm1 .xmm0,
   .vg (.xop (.shift .psrld .xmm1 4)),
   x .pand .xmm0 .xmm9,
   .movdqaLoad .xmm2 (m .r11 0),
   x .pshufb .xmm2 .xmm0,
   .movdqaLoad .xmm0 (m .r11 16),
   x .pshufb .xmm0 .xmm1,
   x .pxor .xmm0 .xmm2]

/-- Propagate the AES-192 tail in XMM6 and XMM7. -/
def schedule192Smear : Prog isa :=
  .block [.vg (.xop (.pshufd .xmm1 .xmm6 0x80)),
   .vg (.xop (.pshufd .xmm0 .xmm7 0xFE)),
   x .pxor .xmm6 .xmm1,
   x .pxor .xmm1 .xmm1,
   x .pxor .xmm6 .xmm0,
   x .movdqa .xmm0 .xmm6,
   .movhlps .xmm6 .xmm1]

/-- Expand from XMM0 and XMM7 without consuming a round constant. -/
def scheduleLowRound : Prog isa :=
  .block [x .movdqa .xmm1 .xmm7,
   .vg (.xop (.shift .pslldq .xmm7 4)),
   x .pxor .xmm7 .xmm1,
   x .movdqa .xmm1 .xmm7,
   .vg (.xop (.shift .pslldq .xmm7 8)),
   x .pxor .xmm7 .xmm1,
   .xload .pxor .xmm7 (.sym ⟨constsName, 384⟩),
   x .movdqa .xmm1 .xmm9,
   x .pandn .xmm1 .xmm0,
   .vg (.xop (.shift .psrld .xmm1 4)),
   x .pand .xmm0 .xmm9,
   x .movdqa .xmm2 .xmm11,
   x .pshufb .xmm2 .xmm0,
   x .pxor .xmm0 .xmm1,
   x .movdqa .xmm3 .xmm10,
   x .pshufb .xmm3 .xmm1,
   x .pxor .xmm3 .xmm2,
   x .movdqa .xmm4 .xmm10,
   x .pshufb .xmm4 .xmm0,
   x .pxor .xmm4 .xmm2,
   x .movdqa .xmm2 .xmm10,
   x .pshufb .xmm2 .xmm3,
   x .pxor .xmm2 .xmm0,
   x .movdqa .xmm3 .xmm10,
   x .pshufb .xmm3 .xmm4,
   x .pxor .xmm3 .xmm1,
   x .movdqa .xmm4 .xmm13,
   x .pshufb .xmm4 .xmm2,
   x .movdqa .xmm0 .xmm12,
   x .pshufb .xmm0 .xmm3,
   x .pxor .xmm0 .xmm4,
   x .pxor .xmm0 .xmm7,
   x .movdqa .xmm7 .xmm0]

/-- Consume a round constant from XMM8 before the common low round. -/
def scheduleRound : Prog isa :=
  .seq (.block [x .pxor .xmm1 .xmm1,
   .vg (.xop (.palignr .xmm1 .xmm8 15)),
   .vg (.xop (.palignr .xmm8 .xmm8 15)),
   x .pxor .xmm7 .xmm1,
   .vg (.xop (.pshufd .xmm0 .xmm0 0xFF)),
   .vg (.xop (.palignr .xmm0 .xmm0 1))]) <|
  scheduleLowRound

/-- Adjust a forward round key. -/
def mangleEnc : Prog isa :=
  .block [.vg (.alu .add .rdx (.imm 16)),
   .xload .pxor .xmm4 (.sym ⟨constsName, 384⟩),
   x .pshufb .xmm4 .xmm5,
   x .movdqa .xmm3 .xmm4,
   x .pshufb .xmm4 .xmm5,
   x .pxor .xmm3 .xmm4,
   x .pshufb .xmm4 .xmm5,
   x .pxor .xmm3 .xmm4]

/-- Adjust an inverse round key. -/
def mangleDec : Prog isa :=
  .block [.align 16,
   .leaSym .r11 ⟨constsName, 464⟩,
   x .movdqa .xmm1 .xmm9,
   x .pandn .xmm1 .xmm4,
   .vg (.xop (.shift .psrld .xmm1 4)),
   x .pand .xmm4 .xmm9,
   .movdqaLoad .xmm2 (m .r11 0),
   x .pshufb .xmm2 .xmm4,
   .movdqaLoad .xmm3 (m .r11 16),
   x .pshufb .xmm3 .xmm1,
   x .pxor .xmm3 .xmm2,
   x .pshufb .xmm3 .xmm5,
   .movdqaLoad .xmm2 (m .r11 32),
   x .pshufb .xmm2 .xmm4,
   x .pxor .xmm2 .xmm3,
   .movdqaLoad .xmm3 (m .r11 48),
   x .pshufb .xmm3 .xmm1,
   x .pxor .xmm3 .xmm2,
   x .pshufb .xmm3 .xmm5,
   .movdqaLoad .xmm2 (m .r11 64),
   x .pshufb .xmm2 .xmm4,
   x .pxor .xmm2 .xmm3,
   .movdqaLoad .xmm3 (m .r11 80),
   x .pshufb .xmm3 .xmm1,
   x .pxor .xmm3 .xmm2,
   x .pshufb .xmm3 .xmm5,
   .movdqaLoad .xmm2 (m .r11 96),
   x .pshufb .xmm2 .xmm4,
   x .pxor .xmm2 .xmm3,
   .movdqaLoad .xmm3 (m .r11 112),
   x .pshufb .xmm3 .xmm1,
   x .pxor .xmm3 .xmm2,
   .vg (.alu .add .rdx (.imm (-16)))]

/-- Write one transformed key and advance the ShiftRows index. -/
def scheduleMangle : Prog isa :=
  .seq (.block [x .movdqa .xmm4 .xmm0,
   .xload .movdqa .xmm5 (.sym ⟨constsName, 176⟩),
   .vg (.alu .test .rcx (.reg .rcx))]) <|
  .seq (.ite (.vg .ne) mangleDec mangleEnc) <|
  .block [.movdqaLoad .xmm1 (indexed .r8 .r10 0),
   x .pshufb .xmm3 .xmm1,
   .vg (.alu .add .r8 (.imm (-16))),
   .vg (.alu .and .r8 (.imm 0x30)),
   .vg (.movdquStore (m .rdx 0) .xmm3)]

/-- Initialize the first key, at opposite ends of the schedule for the two directions. -/
def scheduleStart : Prog isa :=
  .seq (call "vpaes_preheat" preheat) <|
  .seq (.block [.xload .movdqa .xmm8 (.sym ⟨constsName, 368⟩),
   .vg (.movdquLoad .xmm0 (m .rdi 0)),
   x .movdqa .xmm3 .xmm0,
   .leaSym .r11 ⟨constsName, 48⟩]) <|
  .seq (call "vpaes_schedule_transform" scheduleTransform) <|
  .seq (.block [x .movdqa .xmm7 .xmm0,
   .leaSym .r10 ⟨constsName, 304⟩,
   .vg (.alu .test .rcx (.reg .rcx))]) <|
  .seq (.ite (.vg .ne) (.block [.movdqaLoad .xmm1 (indexed .r8 .r10 0),
   x .pshufb .xmm3 .xmm1,
   .vg (.movdquStore (m .rdx 0) .xmm3),
   .vg (.alu .xor .r8 (.imm 0x30))]) (.block [.vg (.movdquStore (m .rdx 0) .xmm0)])) <|
  .block [.vg (.alu32 .cmp .rsi (.imm 192))]

/-- The first half of a pass includes the round-count test. On the last
pass all three key sizes jump directly to the same final transform. -/
def rounds (init head tail : Prog isa) : Prog isa :=
  .seq init (.seq head (.ite (.vg .ne) (.loop (.seq tail head) (.vg .ne)) (.block [])))

-- Both exits reach the shared aligned continuation. The back edges target their own DEC.
#guard (layout (.seq (.ite (.vg .e)
    (rounds (.block []) (.block [.dec .rsi]) (.block []))
    (rounds (.block []) (.block [.dec .rsi]) (.block []))) (.block [.align 16])) 0).map Prod.fst ==
    some [0x74, 7, 0x48, 0xff, 0xce, 0x74, 9, 0xeb, 0xf9, 0x48, 0xff, 0xce, 0x74, 2, 0xeb, 0xf9]

-- A changed second visit cannot be encoded as a jump to the first.
example : (layoutArms (.seq (.block []) (.seq (.block [.dec .rsi]) (.ite (.vg .ne)
    (.loop (.seq (.block []) (.block [.dec .rcx])) (.vg .ne)) (.block [])))) 0).isEmpty :=
  by decide +kernel

def key128Init : Prog isa :=
  .block [.vg (.mov32 .rsi (.imm 10))]

def key128Head : Prog isa :=
  .seq (call "vpaes_schedule_round" scheduleRound) <|
  .block [.dec .rsi]

def key128Tail : Prog isa :=
  call "vpaes_schedule_mangle" scheduleMangle

def key128 : Prog isa := rounds key128Init key128Head key128Tail

def key192Init : Prog isa :=
  .seq (.block [.align 16,
   .vg (.movdquLoad .xmm0 (m .rdi 8))]) <|
  .seq (call "vpaes_schedule_transform" scheduleTransform) <|
  .block [x .movdqa .xmm6 .xmm0,
   x .pxor .xmm4 .xmm4,
   .movhlps .xmm6 .xmm4,
   .vg (.mov32 .rsi (.imm 4))]

def key192Head : Prog isa :=
  .seq (call "vpaes_schedule_round" scheduleRound) <|
  .seq (.block [.vg (.xop (.palignr .xmm0 .xmm6 8))]) <|
  .seq (call "vpaes_schedule_mangle" scheduleMangle) <|
  .seq (call "vpaes_schedule_192_smear" schedule192Smear) <|
  .seq (call "vpaes_schedule_mangle" scheduleMangle) <|
  .seq (call "vpaes_schedule_round" scheduleRound) <|
  .block [.dec .rsi]

def key192Tail : Prog isa :=
  .seq (call "vpaes_schedule_mangle" scheduleMangle) <|
  call "vpaes_schedule_192_smear" schedule192Smear

def key192 : Prog isa := rounds key192Init key192Head key192Tail

def key256Init : Prog isa :=
  .seq (.block [.align 16,
   .vg (.movdquLoad .xmm0 (m .rdi 16))]) <|
  .seq (call "vpaes_schedule_transform" scheduleTransform) <|
  .block [.vg (.mov32 .rsi (.imm 7))]

def key256Head : Prog isa :=
  .seq (call "vpaes_schedule_mangle" scheduleMangle) <|
  .seq (.block [x .movdqa .xmm6 .xmm0]) <|
  .seq (call "vpaes_schedule_round" scheduleRound) <|
  .block [.dec .rsi]

def key256Tail : Prog isa :=
  .seq (call "vpaes_schedule_mangle" scheduleMangle) <|
  .seq (.block [.vg (.xop (.pshufd .xmm0 .xmm0 0xFF)),
   x .movdqa .xmm5 .xmm7,
   x .movdqa .xmm7 .xmm6]) <|
  .seq (call "vpaes_schedule_low_round" scheduleLowRound) <|
  .block [x .movdqa .xmm7 .xmm5]

def key256 : Prog isa := rounds key256Init key256Head key256Tail

/-- Transform the last key, store it and clear XMM0–7. -/
def scheduleLast : Prog isa :=
  .seq (.block [.leaSym .r11 ⟨constsName, 432⟩,
   .vg (.alu .test .rcx (.reg .rcx))]) <|
  .seq (.ite (.vg .ne) (.block []) (.block [.movdqaLoad .xmm1 (indexed .r8 .r10 0),
   x .pshufb .xmm0 .xmm1,
   .leaSym .r11 ⟨constsName, 400⟩,
   .vg (.alu .add .rdx (.imm 32))])) <|
  .seq (.block [.vg (.alu .add .rdx (.imm (-16))),
   .xload .pxor .xmm0 (.sym ⟨constsName, 384⟩)]) <|
  .seq (call "vpaes_schedule_transform" scheduleTransform) <|
  .block [.vg (.movdquStore (m .rdx 0) .xmm0),
   x .pxor .xmm0 .xmm0,
   x .pxor .xmm1 .xmm1,
   x .pxor .xmm2 .xmm2,
   x .pxor .xmm3 .xmm3,
   x .pxor .xmm4 .xmm4,
   x .pxor .xmm5 .xmm5,
   x .pxor .xmm6 .xmm6,
   x .pxor .xmm7 .xmm7]

/-- Select by ESI, the key size in bits. RCX selects the direction. -/
def scheduleCore : Prog isa :=
  .seq scheduleStart <|
  .seq (.seq (.ite .a key256 (.ite (.vg .e) key192 key128)) (.block [.align 16])) <|
  scheduleLast

/-- Set up the encryption schedule and return zero. -/
def setEncryptKey : Prog isa :=
  .seq (.block [.vg (.mov32 .rax (.reg .rsi)),
   .vg (.shift32 .shr .rax 5),
   .vg (.alu32 .add .rax (.imm 5)),
   .vg (.store32 (m .rdx 240) .rax),
   .vg (.mov32 .rcx (.imm 0)),
   .vg (.mov32 .r8 (.imm 0x30))]) <|
  .seq (call "vpaes_schedule_core" scheduleCore) <|
  .block [.vg (.alu32 .xor .rax (.reg .rax))]

/-- Set up the decryption schedule and return zero. -/
def setDecryptKey : Prog isa :=
  .seq (.block [.vg (.mov32 .rax (.reg .rsi)),
   .vg (.shift32 .shr .rax 5),
   .vg (.alu32 .add .rax (.imm 5)),
   .vg (.store32 (m .rdx 240) .rax),
   .vg (.shift32 .shl .rax 4),
   .lea .rdx (indexed .rdx .rax 16),
   .vg (.mov32 .rcx (.imm 1)),
   .vg (.mov32 .r8 (.reg .rsi)),
   .vg (.shift32 .shr .r8 1),
   .vg (.alu32 .and .r8 (.imm 32)),
   .vg (.alu32 .xor .r8 (.imm 32))]) <|
  .seq (call "vpaes_schedule_core" scheduleCore) <|
  .block [.vg (.alu32 .xor .rax (.reg .rax))]

/-- Aligned loop body for one block. -/
def encryptCoreRound : List Instr :=
  [.align 16,
   x .movdqa .xmm4 .xmm13,
   x .movdqa .xmm0 .xmm12,
   x .pshufb .xmm4 .xmm2,
   x .pshufb .xmm0 .xmm3,
   x .pxor .xmm4 .xmm5,
   x .movdqa .xmm5 .xmm15,
   x .pxor .xmm0 .xmm4,
   .movdqaLoad .xmm1 (indexed .r11 .r10 (-64)),
   x .pshufb .xmm5 .xmm2,
   .movdqaLoad .xmm4 (indexed .r11 .r10 0),
   x .movdqa .xmm2 .xmm14,
   x .pshufb .xmm2 .xmm3,
   x .movdqa .xmm3 .xmm0,
   x .pxor .xmm2 .xmm5,
   x .pshufb .xmm0 .xmm1,
   .vg (.alu .add .r9 (.imm 16)),
   x .pxor .xmm0 .xmm2,
   x .pshufb .xmm3 .xmm4,
   .vg (.alu .add .r11 (.imm 16)),
   x .pxor .xmm3 .xmm0,
   x .pshufb .xmm0 .xmm1,
   .vg (.alu .and .r11 (.imm 0x30)),
   .vg (.alu .sub .rax (.imm 1)),
   x .pxor .xmm0 .xmm3]

/-- The shared entry ends with the previous flags intact. -/
def encryptCoreEntry : List Instr :=
  [x .movdqa .xmm1 .xmm9,
   x .movdqa .xmm5 .xmm11,
   x .pandn .xmm1 .xmm0,
   .vg (.xop (.shift .psrld .xmm1 4)),
   x .pand .xmm0 .xmm9,
   x .pshufb .xmm5 .xmm0,
   x .movdqa .xmm3 .xmm10,
   x .pxor .xmm0 .xmm1,
   x .pshufb .xmm3 .xmm1,
   x .movdqa .xmm4 .xmm10,
   x .pxor .xmm3 .xmm5,
   x .pshufb .xmm4 .xmm0,
   x .movdqa .xmm2 .xmm10,
   x .pxor .xmm4 .xmm5,
   x .pshufb .xmm2 .xmm3,
   x .movdqa .xmm3 .xmm10,
   x .pxor .xmm2 .xmm0,
   x .pshufb .xmm3 .xmm4,
   .vg (.movdquLoad .xmm5 (m .r9 0)),
   x .pxor .xmm3 .xmm1]

/-- Load the public round count at byte 240 of the schedule. The
encryption kernels also initialize the ShiftRows index here. -/
def loadRounds (enc : Bool) : Prog isa :=
  .block ([.vg (.mov .r9 (.reg .rdx))] ++
    (if enc then [.vg (.mov .r11 (.imm 16))] else []) ++
    [.vg (.mov32 .rax (.mem (m .rdx 240)))])

/-- Process one block with the schedule at RDX. -/
def encryptCore : Prog isa :=
  .seq (loadRounds true) <|
  .seq (.block [x .movdqa .xmm1 .xmm9,
   .xload .movdqa .xmm2 (.sym ⟨constsName, 48⟩),
   x .pandn .xmm1 .xmm0,
   .vg (.movdquLoad .xmm5 (m .r9 0)),
   .vg (.xop (.shift .psrld .xmm1 4)),
   x .pand .xmm0 .xmm9,
   x .pshufb .xmm2 .xmm0,
   .xload .movdqa .xmm0 (.sym ⟨constsName, 64⟩),
   x .pshufb .xmm0 .xmm1,
   x .pxor .xmm2 .xmm5,
   .vg (.alu .add .r9 (.imm 16)),
   x .pxor .xmm0 .xmm2,
   .leaSym .r10 ⟨constsName, 240⟩]) <|
  .seq (.seq (.block encryptCoreEntry) (.ite (.vg .ne)
    (.loop (.seq (.block encryptCoreRound) (.block encryptCoreEntry)) (.vg .ne)) (.block []))) <|
  .block [.movdqaLoad .xmm4 (m .r10 (-96)),
   .movdqaLoad .xmm0 (m .r10 (-80)),
   x .pshufb .xmm4 .xmm2,
   x .pxor .xmm4 .xmm5,
   x .pshufb .xmm0 .xmm3,
   .movdqaLoad .xmm1 (indexed .r11 .r10 64),
   x .pxor .xmm0 .xmm4,
   x .pshufb .xmm0 .xmm1]

/-- Aligned loop body for two blocks. -/
def encryptCore2xRound : List Instr :=
  [.align 16,
   .xload .movdqa .xmm4 (.sym ⟨constsName, 80⟩),
   .xload .movdqa .xmm0 (.sym ⟨constsName, 96⟩),
   x .movdqa .xmm12 .xmm4,
   x .movdqa .xmm6 .xmm0,
   x .pshufb .xmm4 .xmm2,
   x .pshufb .xmm12 .xmm8,
   x .pshufb .xmm0 .xmm3,
   x .pshufb .xmm6 .xmm11,
   x .pxor .xmm4 .xmm5,
   x .pxor .xmm12 .xmm5,
   .xload .movdqa .xmm5 (.sym ⟨constsName, 112⟩),
   x .movdqa .xmm13 .xmm5,
   x .pxor .xmm0 .xmm4,
   x .pxor .xmm6 .xmm12,
   .movdqaLoad .xmm1 (indexed .r11 .r10 (-64)),
   x .pshufb .xmm5 .xmm2,
   x .pshufb .xmm13 .xmm8,
   .movdqaLoad .xmm4 (indexed .r11 .r10 0),
   .xload .movdqa .xmm2 (.sym ⟨constsName, 128⟩),
   x .movdqa .xmm8 .xmm2,
   x .pshufb .xmm2 .xmm3,
   x .pshufb .xmm8 .xmm11,
   x .movdqa .xmm3 .xmm0,
   x .movdqa .xmm11 .xmm6,
   x .pxor .xmm2 .xmm5,
   x .pxor .xmm8 .xmm13,
   x .pshufb .xmm0 .xmm1,
   x .pshufb .xmm6 .xmm1,
   .vg (.alu .add .r9 (.imm 16)),
   x .pxor .xmm0 .xmm2,
   x .pxor .xmm6 .xmm8,
   x .pshufb .xmm3 .xmm4,
   x .pshufb .xmm11 .xmm4,
   .vg (.alu .add .r11 (.imm 16)),
   x .pxor .xmm3 .xmm0,
   x .pxor .xmm11 .xmm6,
   x .pshufb .xmm0 .xmm1,
   x .pshufb .xmm6 .xmm1,
   .vg (.alu .and .r11 (.imm 0x30)),
   .vg (.alu .sub .rax (.imm 1)),
   x .pxor .xmm0 .xmm3,
   x .pxor .xmm6 .xmm11]

/-- The shared entry ends with the previous flags intact. -/
def encryptCore2xEntry : List Instr :=
  [x .movdqa .xmm1 .xmm9,
   x .movdqa .xmm7 .xmm9,
   .xload .movdqa .xmm5 (.sym ⟨constsName, 16⟩),
   x .movdqa .xmm13 .xmm5,
   x .pandn .xmm1 .xmm0,
   x .pandn .xmm7 .xmm6,
   .vg (.xop (.shift .psrld .xmm1 4)),
   .vg (.xop (.shift .psrld .xmm7 4)),
   x .pand .xmm0 .xmm9,
   x .pand .xmm6 .xmm9,
   x .pshufb .xmm5 .xmm0,
   x .pshufb .xmm13 .xmm6,
   x .movdqa .xmm3 .xmm10,
   x .movdqa .xmm11 .xmm10,
   x .pxor .xmm0 .xmm1,
   x .pxor .xmm6 .xmm7,
   x .pshufb .xmm3 .xmm1,
   x .pshufb .xmm11 .xmm7,
   x .movdqa .xmm4 .xmm10,
   x .movdqa .xmm12 .xmm10,
   x .pxor .xmm3 .xmm5,
   x .pxor .xmm11 .xmm13,
   x .pshufb .xmm4 .xmm0,
   x .pshufb .xmm12 .xmm6,
   x .movdqa .xmm2 .xmm10,
   x .movdqa .xmm8 .xmm10,
   x .pxor .xmm4 .xmm5,
   x .pxor .xmm12 .xmm13,
   x .pshufb .xmm2 .xmm3,
   x .pshufb .xmm8 .xmm11,
   x .movdqa .xmm3 .xmm10,
   x .movdqa .xmm11 .xmm10,
   x .pxor .xmm2 .xmm0,
   x .pxor .xmm8 .xmm6,
   x .pshufb .xmm3 .xmm4,
   x .pshufb .xmm11 .xmm12,
   .vg (.movdquLoad .xmm5 (m .r9 0)),
   x .pxor .xmm3 .xmm1,
   x .pxor .xmm11 .xmm7]

/-- Process two blocks with the schedule at RDX. -/
def encryptCore2x : Prog isa :=
  .seq (loadRounds true) <|
  .seq (.block [x .movdqa .xmm1 .xmm9,
   x .movdqa .xmm7 .xmm9,
   .xload .movdqa .xmm2 (.sym ⟨constsName, 48⟩),
   x .movdqa .xmm8 .xmm2,
   x .pandn .xmm1 .xmm0,
   x .pandn .xmm7 .xmm6,
   .vg (.movdquLoad .xmm5 (m .r9 0)),
   .vg (.xop (.shift .psrld .xmm1 4)),
   .vg (.xop (.shift .psrld .xmm7 4)),
   x .pand .xmm0 .xmm9,
   x .pand .xmm6 .xmm9,
   x .pshufb .xmm2 .xmm0,
   x .pshufb .xmm8 .xmm6,
   .xload .movdqa .xmm0 (.sym ⟨constsName, 64⟩),
   x .movdqa .xmm6 .xmm0,
   x .pshufb .xmm0 .xmm1,
   x .pshufb .xmm6 .xmm7,
   x .pxor .xmm2 .xmm5,
   x .pxor .xmm8 .xmm5,
   .vg (.alu .add .r9 (.imm 16)),
   x .pxor .xmm0 .xmm2,
   x .pxor .xmm6 .xmm8,
   .leaSym .r10 ⟨constsName, 240⟩]) <|
  .seq (.seq (.block encryptCore2xEntry) (.ite (.vg .ne)
    (.loop (.seq (.block encryptCore2xRound) (.block encryptCore2xEntry)) (.vg .ne)) (.block []))) <|
  .block [.movdqaLoad .xmm4 (m .r10 (-96)),
   .movdqaLoad .xmm0 (m .r10 (-80)),
   x .movdqa .xmm12 .xmm4,
   x .movdqa .xmm6 .xmm0,
   x .pshufb .xmm4 .xmm2,
   x .pshufb .xmm12 .xmm8,
   x .pxor .xmm4 .xmm5,
   x .pxor .xmm12 .xmm5,
   x .pshufb .xmm0 .xmm3,
   x .pshufb .xmm6 .xmm11,
   .movdqaLoad .xmm1 (indexed .r11 .r10 64),
   x .pxor .xmm0 .xmm4,
   x .pxor .xmm6 .xmm12,
   x .pshufb .xmm0 .xmm1,
   x .pshufb .xmm6 .xmm1]

/-- Aligned loop body for one block. -/
def decryptCoreRound : List Instr :=
  [.align 16,
   .movdqaLoad .xmm4 (m .r10 (-32)),
   .movdqaLoad .xmm1 (m .r10 (-16)),
   x .pshufb .xmm4 .xmm2,
   x .pshufb .xmm1 .xmm3,
   x .pxor .xmm0 .xmm4,
   .movdqaLoad .xmm4 (m .r10 0),
   x .pxor .xmm0 .xmm1,
   .movdqaLoad .xmm1 (m .r10 16),
   x .pshufb .xmm4 .xmm2,
   x .pshufb .xmm0 .xmm5,
   x .pshufb .xmm1 .xmm3,
   x .pxor .xmm0 .xmm4,
   .movdqaLoad .xmm4 (m .r10 32),
   x .pxor .xmm0 .xmm1,
   .movdqaLoad .xmm1 (m .r10 48),
   x .pshufb .xmm4 .xmm2,
   x .pshufb .xmm0 .xmm5,
   x .pshufb .xmm1 .xmm3,
   x .pxor .xmm0 .xmm4,
   .movdqaLoad .xmm4 (m .r10 64),
   x .pxor .xmm0 .xmm1,
   .movdqaLoad .xmm1 (m .r10 80),
   x .pshufb .xmm4 .xmm2,
   x .pshufb .xmm0 .xmm5,
   x .pshufb .xmm1 .xmm3,
   x .pxor .xmm0 .xmm4,
   .vg (.alu .add .r9 (.imm 16)),
   .vg (.xop (.palignr .xmm5 .xmm5 12)),
   x .pxor .xmm0 .xmm1,
   .vg (.alu .sub .rax (.imm 1))]

/-- The shared entry ends with the previous flags intact. -/
def decryptCoreEntry : List Instr :=
  [x .movdqa .xmm1 .xmm9,
   x .pandn .xmm1 .xmm0,
   x .movdqa .xmm2 .xmm11,
   .vg (.xop (.shift .psrld .xmm1 4)),
   x .pand .xmm0 .xmm9,
   x .pshufb .xmm2 .xmm0,
   x .movdqa .xmm3 .xmm10,
   x .pxor .xmm0 .xmm1,
   x .pshufb .xmm3 .xmm1,
   x .movdqa .xmm4 .xmm10,
   x .pxor .xmm3 .xmm2,
   x .pshufb .xmm4 .xmm0,
   x .pxor .xmm4 .xmm2,
   x .movdqa .xmm2 .xmm10,
   x .pshufb .xmm2 .xmm3,
   x .movdqa .xmm3 .xmm10,
   x .pxor .xmm2 .xmm0,
   x .pshufb .xmm3 .xmm4,
   .vg (.movdquLoad .xmm0 (m .r9 0)),
   x .pxor .xmm3 .xmm1]

/-- Process one block with the schedule at RDX. -/
def decryptCore : Prog isa :=
  .seq (loadRounds false) <|
  .seq (.block [x .movdqa .xmm1 .xmm9,
   .xload .movdqa .xmm2 (.sym ⟨constsName, 592⟩),
   x .pandn .xmm1 .xmm0,
   .vg (.mov .r11 (.reg .rax)),
   .vg (.xop (.shift .psrld .xmm1 4)),
   .vg (.movdquLoad .xmm5 (m .r9 0)),
   .vg (.shift .shl .r11 4),
   x .pand .xmm0 .xmm9,
   x .pshufb .xmm2 .xmm0,
   .xload .movdqa .xmm0 (.sym ⟨constsName, 608⟩),
   .vg (.alu .xor .r11 (.imm 0x30)),
   .leaSym .r10 ⟨constsName, 656⟩,
   x .pshufb .xmm0 .xmm1,
   .vg (.alu .and .r11 (.imm 0x30)),
   x .pxor .xmm2 .xmm5,
   .xload .movdqa .xmm5 (.sym ⟨constsName, 224⟩),
   x .pxor .xmm0 .xmm2,
   .vg (.alu .add .r9 (.imm 16)),
   .vg (.alu .add .r11 (.reg .r10))]) <|
  .seq (.seq (.block decryptCoreEntry) (.ite (.vg .ne)
    (.loop (.seq (.block decryptCoreRound) (.block decryptCoreEntry)) (.vg .ne)) (.block []))) <|
  .block [.movdqaLoad .xmm4 (m .r10 96),
   x .pshufb .xmm4 .xmm2,
   x .pxor .xmm4 .xmm0,
   .movdqaLoad .xmm0 (m .r10 112),
   .movdqaLoad .xmm2 (m .r11 (-352)),
   x .pshufb .xmm0 .xmm3,
   x .pxor .xmm0 .xmm4,
   x .pshufb .xmm0 .xmm2]

/-- Encrypt one block from RDI to RSI. -/
def encrypt : Prog isa :=
  .seq (.block [.vg (.movdquLoad .xmm0 (m .rdi 0))]) <|
  .seq (call "vpaes_preheat" preheat) <|
  .seq (call "vpaes_encrypt_core" encryptCore) <|
  .block [.vg (.movdquStore (m .rsi 0) .xmm0)]

/-- Decrypt one block from RDI to RSI. -/
def decrypt : Prog isa :=
  .seq (.block [.vg (.movdquLoad .xmm0 (m .rdi 0))]) <|
  .seq (call "vpaes_preheat" preheat) <|
  .seq (call "vpaes_decrypt_core" decryptCore) <|
  .block [.vg (.movdquStore (m .rsi 0) .xmm0)]

/-- Consume the leading block of an odd-length input. -/
def ctrOdd : Prog isa :=
  .seq (.block [.vg (.movdquLoad .xmm7 (m .rdi 0))]) <|
  .seq (call "vpaes_encrypt_core" encryptCore) <|
  .block [x .pxor .xmm0 .xmm7,
   x .paddd .xmm6 .xmm8,
   .vg (.movdquStore (indexed .rsi .rdi 0) .xmm0),
   .vg (.alu .sub .rcx (.imm 1)),
   .lea .rdi (m .rdi 16)]

/-- Process two counters and advance both by two. -/
def ctrPair : Prog isa :=
  .seq (.block [.xload .movdqa .xmm1 (.sym ⟨constsName, 784⟩),
   x .movdqa .xmm0 .xmm14,
   x .movdqa .xmm6 .xmm15,
   x .pshufb .xmm0 .xmm1,
   x .pshufb .xmm6 .xmm1]) <|
  .seq (call "vpaes_encrypt_core_2x" encryptCore2x) <|
  .block [.vg (.movdquLoad .xmm1 (m .rdi 0)),
   .vg (.movdquLoad .xmm2 (m .rdi 16)),
   .xload .movdqa .xmm3 (.sym ⟨constsName, 816⟩),
   x .pxor .xmm0 .xmm1,
   x .pxor .xmm6 .xmm2,
   x .paddd .xmm14 .xmm3,
   x .paddd .xmm15 .xmm3,
   .vg (.movdquStore (indexed .rsi .rdi 0) .xmm0),
   .vg (.movdquStore (indexed .rsi .rdi 16) .xmm6),
   .vg (.alu .sub .rcx (.imm 2)),
   .lea .rdi (m .rdi 32)]

/-- Start with consecutive counters in XMM14 and XMM15. -/
def ctrPairs : Prog isa :=
  .seq (.block [x .movdqa .xmm14 .xmm6,
   x .movdqa .xmm15 .xmm6,
   x .paddd .xmm15 .xmm8]) <|
  .loop ctrPair (.vg .ne)

/-- A single block bypasses the pair loop. -/
def ctrNonempty : Prog isa :=
  .seq (.block [.vg (.movdquLoad .xmm0 (m .r8 0)),
   .xload .movdqa .xmm8 (.sym ⟨constsName, 800⟩),
   .vg (.alu .sub .rsi (.reg .rdi))]) <|
  .seq (call "vpaes_preheat" preheat) <|
  .seq (.block [x .movdqa .xmm6 .xmm0,
   .xload .pshufb .xmm6 (.sym ⟨constsName, 784⟩),
   .vg (.alu .test .rcx (.imm 1))]) <|
  .ite (.vg .e) ctrPairs (.seq ctrOdd (.ite (.vg .e) (.block []) ctrPairs))

/-- CTR with a block count in RDX and the initial counter at R8. -/
def ctr32EncryptBlocks : Prog isa :=
  .seq (.block [.xchg .rdx .rcx,
   .vg (.alu .test .rcx (.reg .rcx))]) <|
  .ite (.vg .e) (.block []) ctrNonempty

/-- Chain the ciphertext in XMM6. -/
def cbcEnc : Prog isa :=
  .seq (.block [.align 16,
   .vg (.movdquLoad .xmm0 (m .rdi 0)),
   x .pxor .xmm0 .xmm6]) <|
  .seq (call "vpaes_encrypt_core" encryptCore) <|
  .block [x .movdqa .xmm6 .xmm0,
   .vg (.movdquStore (indexed .rsi .rdi 0) .xmm0),
   .lea .rdi (m .rdi 16),
   .vg (.alu .sub .rcx (.imm 16))]

/-- Save the input in XMM7 before overwriting it. -/
def cbcDec : Prog isa :=
  .seq (.block [.align 16,
   .vg (.movdquLoad .xmm0 (m .rdi 0)),
   x .movdqa .xmm7 .xmm0]) <|
  .seq (call "vpaes_decrypt_core" decryptCore) <|
  .block [x .pxor .xmm0 .xmm6,
   x .movdqa .xmm6 .xmm7,
   .vg (.movdquStore (indexed .rsi .rdi 0) .xmm0),
   .lea .rdi (m .rdi 16),
   .vg (.alu .sub .rcx (.imm 16))]

/-- R9D selects the loop. Write the last chaining value back to the IV. -/
def cbcNonempty : Prog isa :=
  .seq (.block [.vg (.movdquLoad .xmm6 (m .r8 0)),
   .vg (.alu .sub .rsi (.reg .rdi))]) <|
  .seq (call "vpaes_preheat" preheat) <|
  .seq (.block [.vg (.alu32 .cmp .r9 (.imm 0))]) <|
  .seq (.ite (.vg .e) (.loop cbcDec (.vg .ae))
    (.seq (.block [.jmpAlign 16]) (.loop cbcEnc (.vg .ae)))) <|
  .block [.vg (.movdquStore (m .r8 0) .xmm6)]

/-- CBC in either direction, with a byte count in RDX. -/
def cbcEncrypt : Prog isa :=
  .seq (.block [.xchg .rdx .rcx,
   .vg (.alu .sub .rcx (.imm 16))]) <|
  .ite (.vg .b) (.block []) cbcNonempty

end Rind.X86_64.Vpaes
