-- Copyright 2015-2016 The OpenSSL Project Authors. All Rights Reserved.
-- SPDX-License-Identifier: Apache-2.0

module
public import RindIsa.AArch64
@[expose] public section

/-! Helpers from aws-lc's vpaes-armv8.pl. The key preheat
loads the tables once, before any of these calls. Each row is one NEON
register, least significant byte first in memory. -/

namespace Rind.AArch64.Vpaes

open VG VG.AArch64

/-- The rows of VPAES_CONSTS in address order. -/
def rows : List (BitVec 128) :=
  [0x0c0f0e0d080b0a090407060500030201, 0x000302010c0f0e0d080b0a0904070605,
   0x04070605000302010c0f0e0d080b0a09, 0x080b0a0904070605000302010c0f0e0d,
   0x0e0d0c0f0a09080b0605040702010003, 0x0a09080b06050407020100030e0d0c0f,
   0x06050407020100030e0d0c0f0a09080b, 0x020100030e0d0c0f0a09080b06050407,
   0x0f0e0d0c0b0a09080706050403020100, 0x0b06010c07020d08030e09040f0a0500,
   0x070e050c030a01080f060d040b020900, 0x0306090c0f0205080b0e0104070a0d00,
   0x040703090a0b0c020e05060f0d080180, 0x030d0e0c0205080901040a060f0b0780,
   0xcabae09052227808c2b2e8985a2a7000, 0xcd80b1fcb0fdcc814c01307d317c4d00,
   0x15aabf7ac502a878d0d26d176fbdc700, 0x8e1e90d1412b35facfe474a55fbb6a00,
   0x3bf7ccc10d2ed9ef3618d415fae22300, 0xa5df7a6e142af544b19be18fcb503e00,
   0xc2a163c8ab82234a69eb88400ae12900, 0x5eb7e955bc982fcde27a93c60b712400,
   0x154a411e114e451a0f505b040b545f00, 0x12771772f491f19486e383e660056500,
   0xc7aa6db9d4943e2d1387ea537ef94000, 0xca4b8159d8c58e9c12d7560f93441d00,
   0xcad51f504f994cc9851c03539a86d600, 0x725e2c9eb2fba565c03b1789ecd74900,
   0xf56e9b13882a44397d57ccdfe6b1a200, 0x2931180d15deefd33ce2faf724c6cb00,
   0x602646f6b0f2d404d022649296b44200, 0xf3ff0c3e3255aa6bc19498a6cd596700,
   0x2242600464b4f6b046f2929626d4d000, 0x9467f36b98593e320c55a6cdffaac100,
   0x0740e3a45a1dbef9feb91a5da3e44700, 0x5fdc69eaab289d1e41c277f4b5368300,
   0x03d653861cc94c999a4fca1f8550d500, 0xd993256f7e3482c8115beda7b6fc4a00,
   0x53859a4c994f5086d5031cca1fc9d600, 0xcd5ef96a20b31487a23196054fdc7be8,
   0x4aed933482255bfcb6116fc87ed9a700, 0x8bb89face9dafdce4576516227143300,
   0x702a98084d7c7d811f8391b9af9deeb6, 0xf7974121debe6808ff9f4929d6b66000,
   0xe10d5db1b05c0ce001edbd5150bcec00, 0x1dfeb95a5dbef91a07e4a34047a4e300,
   0x2841c2abf49d1e775f36b5dc83ea6900]

/-- The words the object comparison reads, including the round constants. -/
def table : List (BitVec 32) :=
  rows.flatMap fun x => [vword x 0, vword x 1, vword x 2, vword x 3]

def consts := "VPAES_CONSTS"

/-- The preheats use fixed public addresses for the lookup tables. -/
def keyPreheat : List Instr :=
  [.adrOffset .x10 consts 192, .moviB .v16 0x5b, .adrOffset .x11 consts 288, .moviB .v17 15,
   .ld1 4 .d2 .v18 .x10 false, .adrOffset .x10 consts 544, .ld1 2 .d2 .v22 .x11 false,
   .vg (.adrSym .x11 consts), .ld1 4 .d2 .v24 .x10 true, .ld1 4 .d2 .v28 .x10 true,
   .ld1 1 .d2 .v8 .x10 false, .ld1 1 .d2 .v9 .x11 false]

def encryptPreheat : List Instr :=
  [.adrOffset .x10 consts 192, .moviB .v17 15, .ld1 2 .d2 .v18 .x10 true,
   .ld1 4 .d2 .v20 .x10 true, .ld1 4 .d2 .v24 .x10 false]

def decryptPreheat : List Instr :=
  [.adrOffset .x10 consts 192, .moviB .v17 15, .adrOffset .x11 consts 352,
   .ld1 2 .d2 .v18 .x10 true, .ld1 4 .d2 .v20 .x11 true, .ld1 4 .d2 .v24 .x11 true,
   .ld1 4 .d2 .v28 .x11 false]

def vop (op : VOp) : Instr := .vg (.vop op)

/-- Apply a change of basis using a table for each nibble. -/
def transform : List Instr :=
  [vop (.logic .and .v1 .v0 .v17), vop (.shift .ushr .b16 .v0 .v0 4),
   vop (.tbl .v2 .v20 .v1), vop (.tbl .v0 .v21 .v0), vop (.logic .eor .v0 .v0 .v2)]

/-- Extend the short half of the AES-192 key by two words. -/
def smear : List Instr :=
  [.moviB .v1 0, vop (.dupE .s4 .v0 .v7 3), vop (.insE .s4 .v1 3 .v6 2),
   vop (.insE .s4 .v0 0 .v7 2), vop (.logic .eor .v6 .v6 .v1),
   vop (.logic .eor .v1 .v1 .v1), vop (.logic .eor .v6 .v6 .v0),
   vop (.mov .v0 .v6), vop (.insE .d2 .v6 0 .v1 0)]

/-- The AES-256 half-round, also the shared suffix of a full schedule round. -/
def lowRound : List Instr :=
  [vop (.ext .v1 .v4 .v7 12), vop (.logic .eor .v7 .v7 .v1), vop (.ext .v4 .v4 .v7 8),
   vop (.logic .and .v1 .v0 .v17), vop (.shift .ushr .b16 .v0 .v0 4),
   vop (.logic .eor .v7 .v7 .v4), vop (.tbl .v2 .v19 .v1),
   vop (.logic .eor .v1 .v1 .v0), vop (.tbl .v3 .v18 .v0),
   vop (.logic .eor .v3 .v3 .v2), vop (.tbl .v4 .v18 .v1),
   vop (.logic .eor .v7 .v7 .v16), vop (.tbl .v3 .v18 .v3),
   vop (.logic .eor .v4 .v4 .v2), vop (.tbl .v2 .v18 .v4),
   vop (.logic .eor .v3 .v3 .v1), vop (.logic .eor .v2 .v2 .v0),
   vop (.tbl .v4 .v23 .v3), vop (.tbl .v1 .v22 .v2),
   vop (.logic .eor .v1 .v1 .v4), vop (.logic .eor .v0 .v1 .v7),
   vop (.logic .eor .v7 .v1 .v7)]

/-- Inject Rcon, rotate the broadcast final word and fall through. -/
def startRound : List Instr :=
  [.moviB .v4 0, vop (.ext .v1 .v8 .v4 15), vop (.ext .v8 .v8 .v8 15),
   vop (.logic .eor .v7 .v7 .v1), vop (.dupE .s4 .v0 .v0 3),
   vop (.ext .v0 .v0 .v0 1)]

def scheduleRound := startRound ++ lowRound

/-- Only the public round count is loaded before entering the core. -/
def loadRounds : List Instr := [.movReg .x9 .x2, .vg (.ldr .w .x8 .x2 240)]

/-- B jumps directly to the substitution before the first loop test.
The byte check shares this block with the tail of the loop. -/
def coreRounds (body entry : List Instr) : Prog isa :=
  let more : Rind.AArch64.Cond := .vg (.nonzero .w .x8)
  .seq (.block entry) (.ite more (.loop (.seq (.block body) (.block entry)) more) (.block []))

def core (init body entry last : List Instr) : Prog isa :=
  .seq (.block loadRounds) (.seq (.block init) (.seq (coreRounds body entry) (.block last)))

def encryptOneInit : List Instr :=
  [.adrOffset .x11 consts 16, .ld1 1 .d2 .v16 .x9 true, vop (.logic .and .v1 .v7 .v17),
   vop (.shift .ushr .b16 .v0 .v7 4), vop (.tbl .v1 .v20 .v1), vop (.tbl .v2 .v21 .v0),
   vop (.logic .eor .v0 .v1 .v16), vop (.logic .eor .v0 .v0 .v2)]

def encryptOneBody : List Instr :=
  [.vg (.addImm .x .x10 .x11 64), vop (.tbl .v4 .v25 .v2), .ld1 1 .d2 .v1 .x11 true,
   vop (.tbl .v0 .v24 .v3), vop (.logic .eor .v4 .v4 .v16), vop (.tbl .v5 .v27 .v2),
   vop (.logic .eor .v0 .v0 .v4), vop (.tbl .v2 .v26 .v3), .ld1 1 .d2 .v4 .x10 false,
   vop (.tbl .v3 .v0 .v1), vop (.logic .eor .v2 .v2 .v5), vop (.tbl .v0 .v0 .v4),
   vop (.logic .eor .v3 .v3 .v2), vop (.tbl .v4 .v3 .v1), vop (.logic .eor .v0 .v0 .v3),
   .andImm .x11 .x11 63 57, vop (.logic .eor .v0 .v0 .v4), .vg (.subImm .w .x8 .x8 1)]

def encryptOneEntry : List Instr :=
  [vop (.logic .and .v1 .v0 .v17), vop (.shift .ushr .b16 .v0 .v0 4), vop (.tbl .v5 .v19 .v1),
   vop (.logic .eor .v1 .v1 .v0), vop (.tbl .v3 .v18 .v0), vop (.tbl .v4 .v18 .v1),
   vop (.logic .eor .v3 .v3 .v5), vop (.logic .eor .v4 .v4 .v5), vop (.tbl .v2 .v18 .v3),
   vop (.tbl .v3 .v18 .v4), vop (.logic .eor .v2 .v2 .v1), vop (.logic .eor .v3 .v3 .v0),
   .ld1 1 .d2 .v16 .x9 true]

def encryptOneLast : List Instr :=
  [.vg (.addImm .x .x10 .x11 128), vop (.tbl .v4 .v22 .v2), .ld1 1 .d2 .v1 .x10 false,
   vop (.tbl .v0 .v23 .v3), vop (.logic .eor .v4 .v4 .v16), vop (.logic .eor .v0 .v0 .v4),
   vop (.tbl .v0 .v0 .v1)]

def encryptOne := core encryptOneInit encryptOneBody encryptOneEntry encryptOneLast

def encryptPairInit : List Instr :=
  [.adrOffset .x11 consts 16, .ld1 1 .d2 .v16 .x9 true, vop (.logic .and .v1 .v14 .v17),
   vop (.shift .ushr .b16 .v0 .v14 4), vop (.logic .and .v9 .v15 .v17),
   vop (.shift .ushr .b16 .v8 .v15 4), vop (.tbl .v1 .v20 .v1), vop (.tbl .v9 .v20 .v9),
   vop (.tbl .v2 .v21 .v0), vop (.tbl .v10 .v21 .v8), vop (.logic .eor .v0 .v1 .v16),
   vop (.logic .eor .v8 .v9 .v16), vop (.logic .eor .v0 .v0 .v2), vop (.logic .eor .v8 .v8 .v10)]

def encryptPairBody : List Instr :=
  [.vg (.addImm .x .x10 .x11 64), vop (.tbl .v4 .v25 .v2), vop (.tbl .v12 .v25 .v10),
   .ld1 1 .d2 .v1 .x11 true, vop (.tbl .v0 .v24 .v3), vop (.tbl .v8 .v24 .v11),
   vop (.logic .eor .v4 .v4 .v16), vop (.logic .eor .v12 .v12 .v16), vop (.tbl .v5 .v27 .v2),
   vop (.tbl .v13 .v27 .v10), vop (.logic .eor .v0 .v0 .v4), vop (.logic .eor .v8 .v8 .v12),
   vop (.tbl .v2 .v26 .v3), vop (.tbl .v10 .v26 .v11), .ld1 1 .d2 .v4 .x10 false,
   vop (.tbl .v3 .v0 .v1), vop (.tbl .v11 .v8 .v1), vop (.logic .eor .v2 .v2 .v5),
   vop (.logic .eor .v10 .v10 .v13), vop (.tbl .v0 .v0 .v4), vop (.tbl .v8 .v8 .v4),
   vop (.logic .eor .v3 .v3 .v2), vop (.logic .eor .v11 .v11 .v10), vop (.tbl .v4 .v3 .v1),
   vop (.tbl .v12 .v11 .v1), vop (.logic .eor .v0 .v0 .v3), vop (.logic .eor .v8 .v8 .v11),
   .andImm .x11 .x11 63 57, vop (.logic .eor .v0 .v0 .v4), vop (.logic .eor .v8 .v8 .v12),
   .vg (.subImm .w .x8 .x8 1)]

def encryptPairEntry : List Instr :=
  [vop (.logic .and .v1 .v0 .v17), vop (.shift .ushr .b16 .v0 .v0 4), vop (.logic .and .v9 .v8 .v17),
   vop (.shift .ushr .b16 .v8 .v8 4), vop (.tbl .v5 .v19 .v1), vop (.tbl .v13 .v19 .v9),
   vop (.logic .eor .v1 .v1 .v0), vop (.logic .eor .v9 .v9 .v8), vop (.tbl .v3 .v18 .v0),
   vop (.tbl .v11 .v18 .v8), vop (.tbl .v4 .v18 .v1), vop (.tbl .v12 .v18 .v9),
   vop (.logic .eor .v3 .v3 .v5), vop (.logic .eor .v11 .v11 .v13), vop (.logic .eor .v4 .v4 .v5),
   vop (.logic .eor .v12 .v12 .v13), vop (.tbl .v2 .v18 .v3), vop (.tbl .v10 .v18 .v11),
   vop (.tbl .v3 .v18 .v4), vop (.tbl .v11 .v18 .v12), vop (.logic .eor .v2 .v2 .v1),
   vop (.logic .eor .v10 .v10 .v9), vop (.logic .eor .v3 .v3 .v0), vop (.logic .eor .v11 .v11 .v8),
   .ld1 1 .d2 .v16 .x9 true]

def encryptPairLast : List Instr :=
  [.vg (.addImm .x .x10 .x11 128), vop (.tbl .v4 .v22 .v2), vop (.tbl .v12 .v22 .v10),
   .ld1 1 .d2 .v1 .x10 false, vop (.tbl .v0 .v23 .v3), vop (.tbl .v8 .v23 .v11),
   vop (.logic .eor .v4 .v4 .v16), vop (.logic .eor .v12 .v12 .v16), vop (.logic .eor .v0 .v0 .v4),
   vop (.logic .eor .v8 .v8 .v12), vop (.tbl .v0 .v0 .v1), vop (.tbl .v1 .v8 .v1)]

def encryptPair := core encryptPairInit encryptPairBody encryptPairEntry encryptPairLast

def decryptOneInit : List Instr :=
  [.vg (.lsl .x .x11 .x8 4), .eorImm .x11 .x11 2 60, .adrOffset .x10 consts 128,
   .andImm .x11 .x11 2 60, .vg (.add .x .x11 .x11 .x10), .adrOffset .x10 consts 48,
   .ld1 1 .d2 .v16 .x9 true, vop (.logic .and .v1 .v7 .v17), vop (.shift .ushr .b16 .v0 .v7 4),
   vop (.tbl .v2 .v20 .v1), .ld1 1 .d2 .v5 .x10 false, vop (.tbl .v0 .v21 .v0),
   vop (.logic .eor .v2 .v2 .v16), vop (.logic .eor .v0 .v0 .v2)]

def decryptOneBody : List Instr :=
  [vop (.tbl .v4 .v24 .v2), vop (.tbl .v1 .v25 .v3), vop (.logic .eor .v0 .v4 .v16),
   vop (.logic .eor .v0 .v0 .v1), vop (.tbl .v4 .v26 .v2), vop (.tbl .v0 .v0 .v5),
   vop (.tbl .v1 .v27 .v3), vop (.logic .eor .v0 .v0 .v4), vop (.logic .eor .v0 .v0 .v1),
   vop (.tbl .v4 .v28 .v2), vop (.tbl .v0 .v0 .v5), vop (.tbl .v1 .v29 .v3),
   vop (.logic .eor .v0 .v0 .v4), vop (.logic .eor .v0 .v0 .v1), vop (.tbl .v4 .v30 .v2),
   vop (.tbl .v0 .v0 .v5), vop (.tbl .v1 .v31 .v3), vop (.logic .eor .v0 .v0 .v4),
   vop (.ext .v5 .v5 .v5 12), vop (.logic .eor .v0 .v0 .v1), .vg (.subImm .w .x8 .x8 1)]

def decryptOneEntry : List Instr :=
  [vop (.logic .and .v1 .v0 .v17), vop (.shift .ushr .b16 .v0 .v0 4), vop (.tbl .v2 .v19 .v1),
   vop (.logic .eor .v1 .v1 .v0), vop (.tbl .v3 .v18 .v0), vop (.tbl .v4 .v18 .v1),
   vop (.logic .eor .v3 .v3 .v2), vop (.logic .eor .v4 .v4 .v2), vop (.tbl .v2 .v18 .v3),
   vop (.tbl .v3 .v18 .v4), vop (.logic .eor .v2 .v2 .v1), vop (.logic .eor .v3 .v3 .v0),
   .ld1 1 .d2 .v16 .x9 true]

def decryptOneLast : List Instr :=
  [vop (.tbl .v4 .v22 .v2), .ld1 1 .d2 .v2 .x11 false, vop (.tbl .v1 .v23 .v3),
   vop (.logic .eor .v4 .v4 .v16), vop (.logic .eor .v0 .v1 .v4), vop (.tbl .v0 .v0 .v2)]

def decryptOne := core decryptOneInit decryptOneBody decryptOneEntry decryptOneLast

def decryptPairInit : List Instr :=
  [.vg (.lsl .x .x11 .x8 4), .eorImm .x11 .x11 2 60, .adrOffset .x10 consts 128,
   .andImm .x11 .x11 2 60, .vg (.add .x .x11 .x11 .x10), .adrOffset .x10 consts 48,
   .ld1 1 .d2 .v16 .x9 true, vop (.logic .and .v1 .v14 .v17), vop (.shift .ushr .b16 .v0 .v14 4),
   vop (.logic .and .v9 .v15 .v17), vop (.shift .ushr .b16 .v8 .v15 4), vop (.tbl .v2 .v20 .v1),
   vop (.tbl .v10 .v20 .v9), .ld1 1 .d2 .v5 .x10 false, vop (.tbl .v0 .v21 .v0),
   vop (.tbl .v8 .v21 .v8), vop (.logic .eor .v2 .v2 .v16), vop (.logic .eor .v10 .v10 .v16),
   vop (.logic .eor .v0 .v0 .v2), vop (.logic .eor .v8 .v8 .v10)]

def decryptPairBody : List Instr :=
  [vop (.tbl .v4 .v24 .v2), vop (.tbl .v12 .v24 .v10), vop (.tbl .v1 .v25 .v3),
   vop (.tbl .v9 .v25 .v11), vop (.logic .eor .v0 .v4 .v16), vop (.logic .eor .v8 .v12 .v16),
   vop (.logic .eor .v0 .v0 .v1), vop (.logic .eor .v8 .v8 .v9), vop (.tbl .v4 .v26 .v2),
   vop (.tbl .v12 .v26 .v10), vop (.tbl .v0 .v0 .v5), vop (.tbl .v8 .v8 .v5),
   vop (.tbl .v1 .v27 .v3), vop (.tbl .v9 .v27 .v11), vop (.logic .eor .v0 .v0 .v4),
   vop (.logic .eor .v8 .v8 .v12), vop (.logic .eor .v0 .v0 .v1), vop (.logic .eor .v8 .v8 .v9),
   vop (.tbl .v4 .v28 .v2), vop (.tbl .v12 .v28 .v10), vop (.tbl .v0 .v0 .v5),
   vop (.tbl .v8 .v8 .v5), vop (.tbl .v1 .v29 .v3), vop (.tbl .v9 .v29 .v11),
   vop (.logic .eor .v0 .v0 .v4), vop (.logic .eor .v8 .v8 .v12), vop (.logic .eor .v0 .v0 .v1),
   vop (.logic .eor .v8 .v8 .v9), vop (.tbl .v4 .v30 .v2), vop (.tbl .v12 .v30 .v10),
   vop (.tbl .v0 .v0 .v5), vop (.tbl .v8 .v8 .v5), vop (.tbl .v1 .v31 .v3), vop (.tbl .v9 .v31 .v11),
   vop (.logic .eor .v0 .v0 .v4), vop (.logic .eor .v8 .v8 .v12), vop (.ext .v5 .v5 .v5 12),
   vop (.logic .eor .v0 .v0 .v1), vop (.logic .eor .v8 .v8 .v9), .vg (.subImm .w .x8 .x8 1)]

def decryptPairEntry : List Instr :=
  [vop (.logic .and .v1 .v0 .v17), vop (.shift .ushr .b16 .v0 .v0 4), vop (.logic .and .v9 .v8 .v17),
   vop (.shift .ushr .b16 .v8 .v8 4), vop (.tbl .v2 .v19 .v1), vop (.tbl .v10 .v19 .v9),
   vop (.logic .eor .v1 .v1 .v0), vop (.logic .eor .v9 .v9 .v8), vop (.tbl .v3 .v18 .v0),
   vop (.tbl .v11 .v18 .v8), vop (.tbl .v4 .v18 .v1), vop (.tbl .v12 .v18 .v9),
   vop (.logic .eor .v3 .v3 .v2), vop (.logic .eor .v11 .v11 .v10), vop (.logic .eor .v4 .v4 .v2),
   vop (.logic .eor .v12 .v12 .v10), vop (.tbl .v2 .v18 .v3), vop (.tbl .v10 .v18 .v11),
   vop (.tbl .v3 .v18 .v4), vop (.tbl .v11 .v18 .v12), vop (.logic .eor .v2 .v2 .v1),
   vop (.logic .eor .v10 .v10 .v9), vop (.logic .eor .v3 .v3 .v0), vop (.logic .eor .v11 .v11 .v8),
   .ld1 1 .d2 .v16 .x9 true]

def decryptPairLast : List Instr :=
  [vop (.tbl .v4 .v22 .v2), vop (.tbl .v12 .v22 .v10), vop (.tbl .v1 .v23 .v3),
   vop (.tbl .v9 .v23 .v11), .ld1 1 .d2 .v2 .x11 false, vop (.logic .eor .v4 .v4 .v16),
   vop (.logic .eor .v12 .v12 .v16), vop (.logic .eor .v0 .v1 .v4), vop (.logic .eor .v8 .v9 .v12),
   vop (.tbl .v0 .v0 .v2), vop (.tbl .v1 .v8 .v2)]

def decryptPair := core decryptPairInit decryptPairBody decryptPairEntry decryptPairLast

def oneBlock (dir : String) (preheat : List Instr) (cipher : Prog isa) : Prog isa :=
  let base := "rind_low::low::aarch64::vpaes_armv8::vpaes_" ++ dir
  .seq (.block [.stpFrame, .movFp, .ld1 1 .b16 .v7 .x0 false])
    (.seq (.call (base ++ "_preheat") (.block preheat))
      (.seq (.call (base ++ "_core") cipher) (.block [.st1 1 .b16 .v0 .x1 false, .restoreFrame16])))

def encrypt := oneBlock "encrypt" encryptPreheat encryptOne
def decrypt := oneBlock "decrypt" decryptPreheat decryptOne

def helper (name : String) (body : Prog isa) : Prog isa :=
  .call ("rind_low::low::aarch64::vpaes_armv8::vpaes_" ++ name) body

def seqs : List (Prog isa) → Prog isa
  | [] => .block []
  | [a] => a
  | a :: r => .seq a (seqs r)

def mangleEnc : List Instr :=
  [vop (.logic .eor .v4 .v0 .v16), .vg (.addImm .x .x2 .x2 16), vop (.tbl .v4 .v4 .v9),
   vop (.tbl .v1 .v4 .v9), vop (.tbl .v3 .v1 .v9), vop (.logic .eor .v4 .v4 .v1),
   .ld1 1 .d2 .v1 .x8 false, vop (.logic .eor .v3 .v3 .v4)]

def mangleDec : List Instr :=
  [.vg (.align 4), vop (.shift .ushr .b16 .v1 .v4 4), vop (.logic .and .v4 .v4 .v17),
   vop (.tbl .v2 .v24 .v4), vop (.tbl .v3 .v25 .v1), vop (.logic .eor .v3 .v3 .v2),
   vop (.tbl .v3 .v3 .v9), vop (.tbl .v2 .v26 .v4), vop (.logic .eor .v2 .v2 .v3),
   vop (.tbl .v3 .v27 .v1), vop (.logic .eor .v3 .v3 .v2), vop (.tbl .v3 .v3 .v9),
   vop (.tbl .v2 .v28 .v4), vop (.logic .eor .v2 .v2 .v3), vop (.tbl .v3 .v29 .v1),
   vop (.logic .eor .v3 .v3 .v2), vop (.tbl .v2 .v30 .v4), vop (.tbl .v3 .v3 .v9),
   vop (.tbl .v4 .v31 .v1), .ld1 1 .d2 .v1 .x8 false, vop (.logic .eor .v2 .v2 .v3),
   vop (.logic .eor .v3 .v4 .v2), .vg (.subImm .x .x2 .x2 16)]

def mangleStore : List Instr :=
  [vop (.tbl .v3 .v3 .v1), .vg (.addImm .x .x8 .x8 48), .andImm .x8 .x8 63 57,
   .st1 1 .d2 .v3 .x2 false]

def decrypting : Rind.AArch64.Cond := .vg (.nonzero .w .x3)

def scheduleMangle : Prog isa :=
  seqs [.block [vop (.mov .v4 .v0)], .ite decrypting (.block mangleDec) (.block mangleEnc),
    .block mangleStore]

def transformCall := helper "schedule_transform" (.block transform)
def mangleCall := helper "schedule_mangle" scheduleMangle
def smearCall := helper "schedule_192_smear" (.block smear)
def roundCall := helper "schedule_round" (.block scheduleRound)

/-- The first key is stored before dispatch on the public key size. -/
def scheduleInit : Prog isa :=
  seqs [.block [.stpFrame, .movFp], helper "key_preheat" (.block keyPreheat),
    .block [.ld1 1 .b16 .v0 .x0 true, vop (.mov .v3 .v0)], transformCall,
    .block [vop (.mov .v7 .v0), .adrOffset .x10 consts 128, .vg (.add .x .x8 .x8 .x10)],
    .ite decrypting
      (.block [.ld1 1 .d2 .v1 .x8 false, vop (.tbl .v3 .v3 .v1), .st1 1 .d2 .v3 .x2 false,
        .eorImm .x8 .x8 2 60])
      (.block [.st1 1 .d2 .v0 .x2 false]),
    .block [.cmpImmW .x1 192]]

def scheduleLoop (init head tail : Prog isa) : Prog isa :=
  let more : Rind.AArch64.Cond := .vg (.nonzero .x .x0)
  .seq init (.seq head (.ite more (.loop (.seq tail head) more) (.block [])))

def decrement : Prog isa := .block [.vg (.subImm .x .x0 .x0 1)]

def schedule128 : Prog isa :=
  scheduleLoop (.block [.vg (.movz .x .x0 10 0)]) (.seq decrement roundCall) mangleCall

def schedule192 : Prog isa :=
  scheduleLoop
    (seqs [.block [.vg (.subImm .x .x0 .x0 8), .ld1 1 .b16 .v0 .x0 false], transformCall,
      .block [vop (.mov .v6 .v0), vop (.logic .eor .v4 .v4 .v4), vop (.insE .d2 .v6 0 .v4 0),
        .vg (.movz .x .x0 4 0)]])
    (seqs [decrement, roundCall, .block [vop (.ext .v0 .v6 .v0 8)], mangleCall, smearCall,
      mangleCall, roundCall])
    (.seq mangleCall smearCall)

def schedule256 : Prog isa :=
  scheduleLoop
    (seqs [.block [.ld1 1 .b16 .v0 .x0 false], transformCall, .block [.vg (.movz .x .x0 7 0)]])
    (seqs [decrement, mangleCall, .block [vop (.mov .v6 .v0)], roundCall])
    (seqs [mangleCall, .block [vop (.dupE .s4 .v0 .v0 3), .moviB .v4 0, vop (.mov .v5 .v7),
      vop (.mov .v7 .v6)], helper "schedule_low_round" (.block lowRound), .block [vop (.mov .v7 .v5)]])

def scheduleLast : Prog isa :=
  seqs [.block [.adrOffset .x11 consts 720],
    .ite decrypting (.block []) (.block [.ld1 1 .d2 .v1 .x8 false, .adrOffset .x11 consts 688,
      .vg (.addImm .x .x2 .x2 32), vop (.tbl .v0 .v0 .v1)]),
    .block [.ld1 2 .d2 .v20 .x11 false, .vg (.subImm .x .x2 .x2 16), vop (.logic .eor .v0 .v0 .v16)],
    transformCall, .block [.st1 1 .d2 .v0 .x2 false, .restoreFrame16]]

def scheduleCore : Prog isa :=
  seqs [scheduleInit, .ite (.flags .hi) schedule256 (.ite (.flags .eq) schedule192 schedule128), scheduleLast]

def setKey (dec : Bool) : Prog isa :=
  seqs [.block [.stpFrame, .movFp, .stpDPre .v8 .v9 16, .vg (.lsr .w .x9 .x1 5),
      .vg (.addImm .w .x9 .x9 5), .vg (.str .w .x9 .x2 240)],
    .block (if dec then [.vg (.lsl .w .x9 .x9 4), .vg (.addImm .x .x2 .x2 16),
        .vg (.add .x .x2 .x2 .x9), .vg (.movz .w .x3 1 0), .vg (.lsr .w .x8 .x1 1),
        .andImm .x8 .x8 1 59, .eorImm .x8 .x8 1 59]
      else [.vg (.movz .w .x3 0 0), .vg (.movz .x .x8 48 0)]),
    helper "schedule_core" scheduleCore,
    .block ((if dec then [] else [.vg (.logic .eor .x .x0 .x0 .x0)]) ++
      [.ldpDPost .v8 .v9 16, .restoreFrame16])]

/-- The pair cores use v8 through v15. Save the low 64 bits required by AAPCS64. -/
def savePairs : List Instr :=
  [.stpFrame, .movFp, .stpDPre .v8 .v9 16, .stpDPre .v10 .v11 16,
    .stpDPre .v12 .v13 16, .stpDPre .v14 .v15 16]

def restorePairs : List Instr :=
  [.ldpDPost .v14 .v15 16, .ldpDPost .v12 .v13 16, .ldpDPost .v10 .v11 16,
    .ldpDPost .v8 .v9 16, .restoreFrame16]

def oddFirst (odd pairs : Prog isa) : Prog isa :=
  .ite (.flags .eq) pairs (.seq odd (.ite (.flags .ls) (.block []) pairs))

def copyCount : List Instr := [.movReg .x12 .x2, .movReg .x2 .x3]

def ctrOdd : Prog isa :=
  seqs [.block [.ld1 1 .b16 .v6 .x0 true], helper "encrypt_core" encryptOne,
    .block [vop (.logic .eor .v0 .v0 .v6), .st1 1 .b16 .v0 .x1 true, .subsImm .x12 .x12 1,
      .vg (.addImm .w .x6 .x6 1), .vg (.rev32 .x7 .x6), vop (.ins .s4 .v7 3 .x7)]]

def ctrPair : Prog isa :=
  seqs [.block [.ld1 2 .b16 .v6 .x0 true], helper "encrypt_2x" encryptPair,
    .block [vop (.logic .eor .v0 .v0 .v6), vop (.logic .eor .v1 .v1 .v7), .st1 2 .b16 .v0 .x1 true,
      .subsImm .x12 .x12 2, .vg (.addImm .w .x7 .x6 1), .vg (.addImm .w .x6 .x6 2),
      .vg (.rev32 .x7 .x7), vop (.ins .s4 .v14 3 .x7), .vg (.rev32 .x7 .x6), vop (.ins .s4 .v15 3 .x7)]]

def ctrPairs : Prog isa :=
  .seq (.block [vop (.mov .v15 .v7), vop (.mov .v14 .v7), .vg (.addImm .w .x6 .x6 1),
      .vg (.rev32 .x7 .x6), vop (.ins .s4 .v15 3 .x7)]) (.loop ctrPair (.flags .hi))

def ctr : Prog isa :=
  seqs [.block savePairs, .ite (.vg (.zero .x .x2)) (.block [])
    (seqs [.block (copyCount ++ [.vg (.ldr .w .x6 .x4 12), .ld1 1 .b16 .v7 .x4 false]),
      helper "encrypt_preheat" (.block encryptPreheat), .block [.tstBit .x12 0, .vg (.rev32 .x6 .x6)],
      oddFirst ctrOdd ctrPairs]), .block restorePairs]

def cbcEncStep : Prog isa :=
  seqs [.block [.ld1 1 .b16 .v7 .x0 true, vop (.logic .eor .v7 .v7 .v0)],
    helper "encrypt_core" encryptOne, .block [.st1 1 .b16 .v0 .x1 true, .subsImm .x12 .x12 16]]

def cbcEnc : Prog isa :=
  .seq (.seq (.block ([.stpFrame, .movFp] ++ copyCount ++ [.ld1 1 .b16 .v0 .x4 false]))
      (helper "encrypt_preheat" (.block encryptPreheat)))
    (.seq (.loop cbcEncStep (.flags .hi)) (.block [.st1 1 .b16 .v0 .x4 false, .restoreFrame16]))

def cbcOdd : Prog isa :=
  seqs [.block [.ld1 1 .b16 .v7 .x0 true], helper "decrypt_core" decryptOne,
    .block [vop (.logic .eor .v0 .v0 .v6), vop (.logic .orr .v6 .v7 .v7), .st1 1 .b16 .v0 .x1 true,
      .subsImm .x12 .x12 16]]

def cbcPair : Prog isa :=
  seqs [.block [.ld1 2 .b16 .v14 .x0 true], helper "decrypt_2x" decryptPair,
    .block [vop (.logic .eor .v0 .v0 .v6), vop (.logic .eor .v1 .v1 .v14), vop (.logic .orr .v6 .v15 .v15),
      .st1 2 .b16 .v0 .x1 true, .subsImm .x12 .x12 32]]

def cbcDec : Prog isa :=
  seqs [.block (savePairs ++ copyCount ++ [.ld1 1 .b16 .v6 .x4 false]),
    helper "decrypt_preheat" (.block decryptPreheat), .block [.tstBit .x12 4],
    oddFirst cbcOdd (.seq (.block [.vg (.align 4)]) (.loop cbcPair (.flags .hi))),
    .block (.st1 1 .b16 .v6 .x4 false :: restorePairs)]

def cbc : Prog isa :=
  .ite (.vg (.zero .x .x2)) (.block [])
    (.seq (.block [.cmpImmW .x5 0]) (.ite (.flags .eq) cbcDec cbcEnc))

end Rind.AArch64.Vpaes
