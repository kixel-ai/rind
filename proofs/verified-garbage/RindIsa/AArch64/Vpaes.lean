-- Copyright 2015-2016 The OpenSSL Project Authors. All Rights Reserved.
-- SPDX-License-Identifier: Apache-2.0

module
public import RindIsa.AArch64
@[expose] public section

/-! Register-only helpers from aws-lc's vpaes-armv8.pl. The key preheat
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

end Rind.AArch64.Vpaes
