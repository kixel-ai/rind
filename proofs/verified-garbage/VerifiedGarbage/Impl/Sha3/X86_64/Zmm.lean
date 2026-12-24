module

public import VerifiedGarbage.TCB.X86_64.Isa

/-!
# Keccak-f[1600]: x86-64 with AVX-512

`vg_keccak_f1600_avx512(state = rdi, scratch = rsi)`, with the interface of
`vg_keccak_f1600` (`Impl/Sha3/X86_64.lean`): it applies Keccak-f[1600] to
the state at `rdi`, and leaves `scratch` alone.

The state is in five of the sixteen registers `zmm0`–`zmm15`, five lanes
in each, in the eight quadwords of a register; the other three quadwords
hold values nothing reads. Its rows are loaded with masked loads of five
quadwords (`kLoad`, the mask 0x1F in `eax`), row `y` to `zmm (pin y)`, and
stored back so after the rounds.

The rounds run as a loop of four blocks of six rounds (`round0`–`round5`),
each block leaving the lanes where it found them. Within a block the lanes
move between registers and quadwords: where a round leaves a lane is
where the next one reads it. A round computes `θ` as five column parities,
rotated to each lane with `vpermq` with the indices in a register; `ρ`
with `vprolvq`, each lane of a register by its own count; `π` by where the
lanes go; and `χ` with `vpternlogd`, after `vpermq` brings each lane's
neighbours `(x + 1, y)` and `(x + 2, y)` to its quadword. `ι` is a `vpxord`
with the round constant in quadword 0 of a register and zeros in the
others.

`vpermq`'s indices and `vprolvq`'s counts are constant vectors, of which
four are kept in `zmm12`–`zmm15` for the whole permutation and the others
loaded when used, from the table `tbl`: first, for each round, its round
constant and three zeros (loaded with a 256-bit load, `vmovdqu`, which
zeroes the upper half of the register); then the constant vectors, five
words apart (`cAt`), each with the first three words of the next as its
last three quadwords, which nothing reads either. `rcx = 192 b - 768` in
block `b` counts up to 0, which ends the loop, and indexes the round
constants.

It ends with `vzeroupper`: code that zeroes a vector register with a VEX
instruction (as the cleanup of its callers does) leaves the upper bits of
the vector registers marked as in use, and SSE code run after it, such as
its callers' callers, is then several times slower.

It writes only `rax`, `rcx`, `r8`, the flags and the vector registers.
Every address is a pointer plus a constant, or the table plus `rcx`, and
the only branch is the loop's, so only the pointers can affect timing.
-/

@[expose] public section

namespace VG.Impl.Sha3.X86_64.Zmm

open VG.X86_64

/-- `zmm i`, for `i < 16`. -/
def zr (i : Nat) : XReg :=
  match i with
  | 0 => .xmm0 | 1 => .xmm1 | 2 => .xmm2 | 3 => .xmm3 | 4 => .xmm4 | 5 => .xmm5 | 6 => .xmm6
  | 7 => .xmm7 | 8 => .xmm8 | 9 => .xmm9 | 10 => .xmm10 | 11 => .xmm11 | 12 => .xmm12
  | 13 => .xmm13 | 14 => .xmm14 | _ => .xmm15

/-- The name of the table. -/
def tblName : String := "VG_KECCAK_ZMM_TBL"

/-- The word of the table where constant vector `k` starts. -/
def cAt (k : Nat) : Nat := 96 + 5 * k

/-- The instructions of the rounds, on `zmm i` for `i < 16`. -/
inductive Op
  /-- `vpermq zmm d, zmm i, zmm s`: quadword `j` of `d` is quadword `i[j] mod 8` of `s`. -/
  | perm (d i s : Nat)
  /-- `vprolvq zmm d, zmm s, zmm c`: quadword `j` of `s` rotated left by `c[j] mod 64`. -/
  | rolv (d s c : Nat)
  /-- `vprolq zmm d, zmm s, 1`, as `vprorq` by 63. -/
  | rol1 (d s : Nat)
  /-- `vpxorq zmm d, zmm a, zmm b`. -/
  | xor (d a b : Nat)
  /-- `vpternlogq zmm d, zmm a, zmm b, imm`. -/
  | tern (d a b : Nat) (imm : BitVec 8)
  /-- `vmovdqa64 zmm d, zmm s`. -/
  | mov (d s : Nat)
  /-- `vmovdqu32 zmm d, [r8 + 8 cAt k]`: constant vector `k` of the table. -/
  | ldc (d k : Nat)
  /-- `vmovdqu ymm d, [r8 + rcx + 768 + 32 j]`: the round constant of round
  `j` of the block, and zeros. -/
  | ldrc (d j : Nat)

/-- The table: the round constants, then the constants. -/
def tbl : List (BitVec 64) :=
  [0x0000000000000001, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x0000000000008082, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x800000000000808a, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x8000000080008000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x000000000000808b, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x0000000080000001, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x8000000080008081, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x8000000000008009, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x000000000000008a, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x0000000000000088, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x0000000080008009, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x000000008000000a, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x000000008000808b, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x800000000000008b, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x8000000000008089, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x8000000000008003, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x8000000000008002, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x8000000000000080, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x000000000000800a, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x800000008000000a, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x8000000080008081, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x8000000000008080, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x0000000080000001, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x8000000080008008, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x0000000000000001, 0x0000000000000002, 0x0000000000000003, 0x0000000000000004,
    0x0000000000000000, 0x0000000000000004, 0x0000000000000000, 0x0000000000000001,
    0x0000000000000002, 0x0000000000000003, 0x0000000000000024, 0x000000000000002c,
    0x0000000000000006, 0x0000000000000037, 0x0000000000000014, 0x0000000000000003,
    0x000000000000000a, 0x000000000000002b, 0x0000000000000019, 0x0000000000000027,
    0x0000000000000029, 0x000000000000002d, 0x000000000000000f, 0x0000000000000015,
    0x0000000000000008, 0x0000000000000012, 0x0000000000000002, 0x000000000000003d,
    0x0000000000000038, 0x000000000000000e, 0x0000000000000000, 0x0000000000000001,
    0x000000000000003e, 0x000000000000001c, 0x000000000000001b, 0x0000000000000002,
    0x0000000000000003, 0x0000000000000004, 0x0000000000000000, 0x0000000000000001,
    0x0000000000000003, 0x0000000000000004, 0x0000000000000000, 0x0000000000000001,
    0x0000000000000002, 0x000000000000001b, 0x0000000000000027, 0x000000000000000e,
    0x0000000000000014, 0x0000000000000008, 0x000000000000003e, 0x000000000000002b,
    0x000000000000003d, 0x0000000000000006, 0x000000000000000f, 0x0000000000000000,
    0x0000000000000003, 0x0000000000000012, 0x0000000000000024, 0x0000000000000029,
    0x0000000000000001, 0x000000000000000a, 0x0000000000000002, 0x000000000000002c,
    0x000000000000002d, 0x000000000000001c, 0x0000000000000019, 0x0000000000000038,
    0x0000000000000037, 0x0000000000000015, 0x0000000000000003, 0x000000000000000f,
    0x000000000000000e, 0x0000000000000001, 0x0000000000000037, 0x0000000000000012,
    0x000000000000003e, 0x0000000000000014, 0x000000000000000a, 0x0000000000000015,
    0x0000000000000029, 0x000000000000003d, 0x000000000000001b, 0x000000000000002c,
    0x0000000000000019, 0x0000000000000024, 0x000000000000002b, 0x0000000000000008,
    0x0000000000000002, 0x000000000000001c, 0x0000000000000000, 0x0000000000000006,
    0x0000000000000027, 0x000000000000002d, 0x0000000000000038, 0x0000000000000003,
    0x0000000000000002, 0x0000000000000006, 0x0000000000000015, 0x000000000000001b,
    0x0000000000000012, 0x000000000000002c, 0x000000000000000f, 0x000000000000001c,
    0x0000000000000027, 0x0000000000000024, 0x000000000000002d, 0x000000000000003e,
    0x0000000000000019, 0x000000000000000e, 0x0000000000000029, 0x0000000000000001,
    0x000000000000002b, 0x0000000000000038, 0x0000000000000014, 0x0000000000000000,
    0x000000000000000a, 0x000000000000003d, 0x0000000000000037, 0x0000000000000008,
    0x0000000000000029, 0x0000000000000006, 0x000000000000000e, 0x000000000000000a,
    0x000000000000001c, 0x0000000000000024, 0x000000000000003d, 0x0000000000000027,
    0x0000000000000001, 0x0000000000000015, 0x0000000000000003, 0x000000000000003e,
    0x0000000000000008, 0x000000000000002c, 0x0000000000000038, 0x0000000000000012,
    0x000000000000002b, 0x000000000000001b, 0x000000000000002d, 0x0000000000000037,
    0x0000000000000000, 0x000000000000000f, 0x0000000000000014, 0x0000000000000002,
    0x0000000000000019, 0x0000000000000000, 0x0000000000000015, 0x000000000000002c,
    0x000000000000000e, 0x000000000000002b, 0x0000000000000024, 0x0000000000000038,
    0x000000000000000a, 0x000000000000001b, 0x000000000000000f, 0x0000000000000003,
    0x000000000000001c, 0x000000000000002d, 0x0000000000000014, 0x000000000000003d,
    0x0000000000000029, 0x0000000000000037, 0x0000000000000002, 0x0000000000000027,
    0x000000000000003e, 0x0000000000000012, 0x0000000000000019, 0x0000000000000001,
    0x0000000000000008, 0x0000000000000006, 0x0000000000000000, 0x0000000000000002,
    0x0000000000000004, 0x0000000000000001, 0x0000000000000003, 0x0000000000000002,
    0x0000000000000004, 0x0000000000000001, 0x0000000000000003, 0x0000000000000000,
    0x0000000000000004, 0x0000000000000001, 0x0000000000000003, 0x0000000000000000,
    0x0000000000000002, 0x0000000000000003, 0x0000000000000000, 0x0000000000000002,
    0x0000000000000004, 0x0000000000000001, 0x0000000000000001, 0x0000000000000003,
    0x0000000000000000, 0x0000000000000002, 0x0000000000000004, 0x0000000000000000,
    0x0000000000000000, 0x0000000000000000]

/-- Round 0 of a block. -/
def round0 : List Op :=
  [.mov 5 2, .tern 5 4 1 0x96, .tern 5 3 0 0x96, .perm 6 15 5, .perm 5 12 5, .rol1 6 6,
    .tern 4 5 6 0x96, .tern 1 5 6 0x96, .tern 3 5 6 0x96, .tern 0 5 6 0x96, .tern 2 5 6 0x96, .ldc 5 2,
    .rolv 4 4 5, .ldc 5 3, .rolv 1 1 5, .ldc 5 4, .rolv 3 3 5, .ldc 5 5,
    .rolv 0 0 5, .perm 4 15 4, .ldc 5 6, .rolv 2 2 5, .perm 1 14 1, .perm 3 13 3,
    .perm 0 12 0, .mov 5 2, .tern 5 4 1 0xd2, .ldrc 6 0, .xor 5 5 6, .mov 6 4,
    .tern 6 1 3 0xd2, .tern 1 3 0 0xd2, .tern 3 0 2 0xd2, .tern 0 2 4 0xd2]

/-- Round 1 of a block. -/
def round1 : List Op :=
  [.perm 2 15 5, .perm 4 15 6, .perm 7 12 5, .perm 8 12 6, .perm 9 15 1, .perm 10 15 3,
    .xor 2 5 2, .xor 4 6 4, .xor 9 1 9, .xor 10 3 10, .perm 11 14 2, .tern 2 11 7 0x96,
    .perm 7 12 1, .perm 11 14 4, .tern 4 11 8 0x96, .perm 8 12 3, .perm 11 14 9, .tern 9 11 7 0x96,
    .perm 7 15 0, .xor 7 0 7, .perm 11 14 10, .tern 10 11 8 0x96, .perm 8 12 0, .perm 11 14 7,
    .tern 7 11 8 0x96, .rol1 8 2, .tern 0 10 8 0x96, .rol1 8 4, .rol1 10 10, .ldc 11 9,
    .rolv 0 0 11, .tern 1 4 10 0x96, .rol1 4 9, .rol1 10 7, .tern 5 7 8 0x96, .ldc 7 10,
    .rolv 1 1 7, .perm 0 14 0, .tern 6 2 4 0x96, .tern 3 9 10 0x96, .perm 1 15 1, .ldc 2 11,
    .rolv 2 5 2, .ldc 4 12, .rolv 4 6 4, .ldc 5 13, .rolv 3 3 5, .perm 4 13 4,
    .perm 3 12 3, .mov 5 0, .tern 5 2 4 0xd2, .mov 6 2, .tern 6 4 1 0xd2, .tern 4 1 3 0xd2,
    .tern 1 3 0 0xd2, .tern 3 0 2 0xd2, .perm 0 13 5, .ldrc 2 1, .xor 2 6 2, .perm 4 14 4,
    .perm 1 12 1, .perm 3 15 3]

/-- Round 2 of a block. -/
def round2 : List Op :=
  [.mov 5 2, .tern 5 4 1 0x96, .tern 5 3 0 0x96, .perm 6 13 5, .perm 5 14 5, .rol1 6 6,
    .tern 4 5 6 0x96, .tern 1 5 6 0x96, .tern 0 5 6 0x96, .tern 3 5 6 0x96, .tern 2 5 6 0x96, .ldc 5 14,
    .rolv 4 4 5, .ldc 5 15, .rolv 1 1 5, .ldc 5 16, .rolv 0 0 5, .ldc 5 17,
    .rolv 3 3 5, .perm 4 14 4, .ldc 5 18, .rolv 2 2 5, .perm 1 12 1, .perm 0 13 0,
    .perm 3 15 3, .mov 5 1, .tern 5 4 2 0xd2, .mov 6 4, .tern 6 2 0 0xd2, .perm 5 14 5,
    .perm 6 15 6, .tern 4 1 3 0x9a, .tern 1 3 0 0x9a, .tern 2 0 3 0xd2, .perm 0 13 4, .perm 1 12 1,
    .ldrc 3 2, .xor 2 2 3]

/-- Round 3 of a block. -/
def round3 : List Op :=
  [.mov 3 2, .tern 3 6 5 0x96, .tern 3 0 1 0x96, .perm 4 15 3, .perm 3 12 3, .rol1 4 4,
    .tern 6 3 4 0x96, .tern 5 3 4 0x96, .tern 0 3 4 0x96, .tern 1 3 4 0x96, .tern 2 3 4 0x96, .ldc 3 19,
    .rolv 3 6 3, .ldc 4 20, .rolv 4 5 4, .ldc 5 21, .rolv 0 0 5, .ldc 5 22,
    .rolv 1 1 5, .perm 3 13 3, .ldc 5 23, .rolv 2 2 5, .perm 4 15 4, .perm 0 12 0,
    .perm 1 14 1, .mov 5 3, .tern 5 0 2 0xd2, .mov 6 0, .tern 6 2 4 0xd2, .mov 7 4,
    .tern 7 1 3 0xd2, .perm 5 15 5, .tern 3 1 0 0xc6, .tern 2 4 1 0xd2, .perm 0 13 6, .perm 1 14 7,
    .perm 3 12 3, .ldrc 4 3, .xor 2 2 4]

/-- Round 4 of a block. -/
def round4 : List Op :=
  [.mov 4 2, .tern 4 5 1 0x96, .tern 4 0 3 0x96, .perm 6 13 4, .perm 4 14 4, .rol1 6 6,
    .tern 5 4 6 0x96, .tern 1 4 6 0x96, .tern 3 4 6 0x96, .tern 0 4 6 0x96, .tern 2 4 6 0x96, .ldc 4 24,
    .rolv 4 5 4, .ldc 5 25, .rolv 1 1 5, .ldc 5 26, .rolv 3 3 5, .ldc 5 27,
    .rolv 0 0 5, .perm 4 14 4, .ldc 5 28, .rolv 2 2 5, .perm 1 12 1, .perm 3 13 3,
    .perm 0 15 0, .mov 5 1, .tern 5 4 2 0xd2, .mov 6 4, .tern 6 2 3 0xd2, .perm 5 12 5,
    .perm 6 14 6, .tern 4 1 0 0x9a, .tern 1 0 3 0x9a, .tern 2 3 0 0xd2, .perm 0 15 4, .perm 1 13 1,
    .ldrc 3 4, .xor 2 2 3]

/-- Round 5 of a block. -/
def round5 : List Op :=
  [.mov 3 2, .tern 3 6 5 0x96, .tern 3 0 1 0x96, .perm 4 14 3, .perm 3 13 3, .rol1 4 4,
    .tern 2 3 4 0x96, .tern 6 3 4 0x96, .tern 5 3 4 0x96, .tern 0 3 4 0x96, .tern 1 3 4 0x96, .ldc 3 29,
    .rolv 2 2 3, .ldc 3 30, .rolv 3 6 3, .ldc 4 31, .rolv 4 5 4, .ldc 5 32,
    .rolv 0 0 5, .ldc 5 33, .rolv 1 1 5, .ldc 5 34, .perm 5 5 2, .ldc 6 35,
    .perm 6 6 2, .ldc 7 36, .perm 2 7 2, .ldc 7 37, .perm 7 7 3, .ldc 8 34,
    .perm 8 8 3, .ldc 9 35, .perm 3 9 3, .ldc 9 38, .perm 9 9 4, .ldc 10 37,
    .perm 10 10 4, .ldc 11 34, .perm 4 11 4, .tern 2 6 5 0x9a, .ldc 5 36, .perm 5 5 0,
    .ldc 6 38, .perm 6 6 0, .ldc 11 37, .perm 0 11 0, .ldrc 11 5, .xor 2 2 11,
    .tern 3 8 7 0x9a, .ldc 7 35, .perm 7 7 1, .ldc 8 36, .perm 8 8 1, .ldc 11 38,
    .perm 1 11 1, .tern 4 10 9 0x9a, .tern 0 6 5 0x9a, .tern 1 8 7 0x9a]

/-- The instruction. -/
def Op.instr : Op → Instr
  | .perm d i s => .zop (.vpermqv (zr d) (zr i) (zr s))
  | .rolv d s c => .zop (.vprolvq (zr d) (zr s) (zr c))
  | .rol1 d s => .zop (.vprorq (zr d) (zr s) 63)
  | .xor d a b => .zop (.zbin .vpxord (zr d) (zr a) (zr b))
  | .tern d a b imm => .zop (.vpternlogd (zr d) (zr a) (zr b) imm)
  | .mov d s => .zop (.vmovdqa64 (zr d) (zr s))
  | .ldc d k => .vmovdqu32Tbl (zr d) { base := .r8, disp := ((8 * cAt k : Nat) : Int) } tblName tbl
  | .ldrc d j => .vmovdquTbl (zr d) { base := .r8, index := some .rcx, disp := ((768 + 32 * j : Nat) : Int) }
      tblName tbl

/-- The register of row `y` between blocks. -/
def pin (y : Nat) : Nat := [2, 4, 1, 3, 0].getD y 0

/-- The constant vectors kept in registers, and their registers. -/
def pinned : List (Nat × Nat) := [(15, 0), (14, 7), (13, 8), (12, 1)]

/-- `rcx`, the constants kept in registers, and the rows from the state at `rdi`. -/
def prologue : List Instr :=
  [.mov .rax (.imm 0x1F), .leaSym .r8 tblName, .mov .rcx (.imm (-768))] ++
  (pinned.map fun p => Op.ldc p.1 p.2).map Op.instr ++
  (List.range 5).flatMap fun y => [.kLoad .rax (zr (pin y)) { base := .rdi, disp := ((40 * y : Nat) : Int) }]

/-- Six rounds, and the next block's round constants (setting ZF after the last). -/
def body : List Instr :=
  (round0 ++ round1 ++ round2 ++ round3 ++ round4 ++ round5).map Op.instr ++
  ([.alu .add .rcx (.imm 192)] : List Instr)

/-- The rows back to the state at `rdi`. -/
def epilogue : List Instr :=
  (List.range 5).flatMap fun y => [.kStore { base := .rdi, disp := ((40 * y : Nat) : Int) } .rax (zr (pin y))]

def permute : Prog isa :=
  .seq (.block prologue) (.seq (.loop (.block body) .ne) (.seq (.block epilogue) (.block [.vop .vzeroupper])))

end VG.Impl.Sha3.X86_64.Zmm
