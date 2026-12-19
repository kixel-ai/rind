module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384Avx2
public import VerifiedGarbage.Impl.Fe48.X86_64.P384Code
public import VerifiedGarbage.Impl.Weierstrass.X86_64.WinJacA
public import VerifiedGarbage.Impl.Weierstrass.X86_64.WinJacOdd

/-!
# P-384 on x86-64 with AVX512_IFMA or AVX2: scalar multiplication by odd 5-bit windows

`vwindow` is `JacWinCfg.windowO` (`Impl/Weierstrass/X86_64/WinJacOdd.lean`)
with the accumulator in vectors (`P384.lean`), and a table of affine points,
not in Montgomery's form, that the vectors make too (`vtab`): `2 P` is added
to `P`, then to each sum, with one `Z` for both (co-Z additions, `tadd`), and
one inversion gives every sum's `Z⁻¹`, the last sum first (`tback`).

ECDH and verification share the longest parts of this code, each a function of its own (`part`): a definition's `f` makes
them functions, or leaves them in place, as the proofs run them.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P384

open VG.Impl.Rsa.X86_64.CrtIfma (at_)
open VG VG.X86_64 VG.Impl.Mont VG.Impl.Mont.X86_64 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86_64

/-- Where the vectors' slots and the constants are in the working space. -/
def SLOTS : Nat := 2240
def KB : Nat := 3296

/-- `2^-384` modulo `p`. -/
def rInv : Nat := 183479889321925461653251752109332205360611897149516305954304919627392402791260477631193651879713439593005062

section
variable (a : Vec := .ifma)

/-- A part of the code as a function of its own, which ECDH and verification share. -/
def part (n : String) (c : Prog isa) : Prog isa :=
  .call (match a with | .ifma => "vg_p384_" ++ n ++ "_ifma" | .avx2 => "vg_p384_" ++ n ++ "_avx2") c

/-- `ymm0`–`ymm7` squared. -/
def sqr4 : Prog isa :=
  match a with
  | .ifma => .call "vg_p384_sqr4_ifma" (.block (carI ++ sqrI))
  | .avx2 => .call "vg_p384_sqr4_avx2" (.block (Avx2.sqrSplit ++ Avx2.sqrTiles))
/-- `ymm0`–`ymm7` by the second factors. -/
def mul4 : Prog isa :=
  match a with
  | .ifma => .call "vg_p384_mul4_ifma" (.block (car2I ++ mulI))
  | .avx2 => .call "vg_p384_mul4_avx2" (.block (Avx2.mulSplit ++ Avx2.mulTiles))
/-- `ymm0`–`ymm7` carried. -/
def carE : List Instr := match a with | .ifma => carI | .avx2 => Avx2.car

/-- The accumulator doubled. -/
def dbl : Prog isa :=
  .seq (sqr4 a) <| .seq (.block (dbl1 8 SLOTS)) <| .seq (sqr4 a) <| .seq (.block (dbl2 8 SLOTS)) <| .seq (sqr4 a) (.block (dbl3 8 SLOTS a))

/-- The entry in its slot added to the accumulator. -/
def add : Prog isa :=
  .seq (.block (add1 8 SLOTS a)) <| .seq (mul4 a) <| .seq (.block (add2 8 SLOTS a)) <| .seq (mul4 a) <| .seq (.block (add3 8 SLOTS a)) <|
  .seq (mul4 a) <| .seq (.block (add4 8 SLOTS a)) <| .seq (mul4 a) (.block (add5 8 SLOTS a))

/-- Where limb `i` of lane `l` of slot `f` is. -/
def la (f l i : Nat) : Nat := SLOTS + (256 * f + 32 * i) + 8 * l

/-- Three words at `a` as four limbs of 48 bits, at `o` and each 32 bytes on (`r9 = 2^48 - 1`). -/
def split3 (a o : Nat) : List Instr :=
  [.mov .rax (.mem (sc a)), .mov .rcx (.mem (sc (a + 8))), .mov .rdx (.mem (sc (a + 16))),
    .mov .r8 (.reg .rax), .alu .and .r8 (.reg .r9), .store (sc o) .r8,
    .shift .shr .rax 48, .mov .r8 (.reg .rcx), .shift .shl .r8 16, .alu .or .rax (.reg .r8), .alu .and .rax (.reg .r9),
    .store (sc (o + 32)) .rax,
    .shift .shr .rcx 32, .mov .r8 (.reg .rdx), .shift .shl .r8 32, .alu .or .rcx (.reg .r8), .alu .and .rcx (.reg .r9),
    .store (sc (o + 64)) .rcx, .shift .shr .rdx 16, .store (sc (o + 96)) .rdx]

/-- The six words at `a` as limbs into lane `l` of the entry's slot. -/
def limbs6 (a l : Nat) : List Instr :=
  [.mov .r9 (.imm (-1)), .shift .shr .r9 16] ++ split3 a (la SE l 0) ++ split3 (a + 24) (la SE l 4)

/-- The words of `x` and `y` at `a` as limbs into lanes 0 and 1 of the entry's slot. -/
def entry (a : Nat) : List Instr :=
  [.mov .r9 (.imm (-1)), .shift .shr .r9 16] ++ split3 a (la SE 0 0) ++ split3 (a + 24) (la SE 0 4) ++
  split3 (a + 48) (la SE 1 0) ++ split3 (a + 72) (la SE 1 4)

/-- `r10` at the constants. -/
def ptr : List Instr := [.mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 KB))]

/-- `ymm0`–`ymm7` into slot `f`. -/
def save (f : Nat) (a : Vec := .ifma) : List Instr := (List.range 8).map fun i => a.sts 8 SLOTS f i i

/-- The entry's slot zero. -/
def zeroE : List Instr := a.pxr 0 :: (List.range 8).map fun i => a.sts 8 SLOTS SE i 0

/-- The constants, and as a number. -/
def kw : List Nat := match a with | .ifma => kwords | .avx2 => Avx2.pool.flatMap fun k => [k.w0, k.w1, k.w2, k.w3]
def knum : Nat := (kw a).foldr (fun w a => w + 2 ^ 64 * a) 0

/-- The first entry as the accumulator. -/
def first (K : JacWinCfg) (a : Vec := .ifma) : Prog isa :=
  .seq (.block (ptr ++ zeroE a ++ entry K.tbl ++
    [.mov32 .rax (.imm 1), .store (sc (la SE 3 0)) .rax] ++ (List.range 8).map fun i => a.lds 8 SLOTS i SE i)) <|
  .seq (sqr4 a) <|
  .block (set1 8 SLOTS a ++ [.alu32 .xor .rax (.reg .rax), .store (sc (la SE 3 0)) .rax, .mov32 .rbx (.imm (BitVec.ofNat 32 (K.J - 1)))])

/-- Iteration `j = rbx - 1`: `R = 32 R + [d_j]P`. The entry is made first, so that its words are in memory when the
addition loads them. -/
def step (K : JacWinCfg) (a : Vec := .ifma) (f : String → Prog isa → Prog isa := fun _ c => c) : Prog isa :=
  .seq (.block ([.alu .sub .rbx (.imm 1)] ++ K.digitO ++ K.selectA)) <|
  .seq (.block K.tc.negY) <|
  .seq (.block (entry K.E.x ++ ptr ++ load 8 SLOTS ++ [.mov32 .r11 (.imm 5)])) <|
  .seq (.loop (.seq (f "double" (dbl a)) (.block [.alu .sub .r11 (.imm 1)])) .ne) <|
  .seq (f "add" (add a)) (.block [.alu .test .rbx (.reg .rbx)])

/-- The odd limbs of lane `l` of slot `ST` as words, and what is above them in `r14`. -/
def packO (l : Nat) : List Instr :=
  [.mov .rax (.mem (sc (la ST l 1))), .mov .rcx (.mem (sc (la ST l 3))), .mov .rdx (.mem (sc (la ST l 5))), .mov .r14 (.mem (sc (la ST l 7))),
    .mov .r8 (.reg .rax), .shift .shl .r8 48, .shift .shr .rax 16, .mov .r9 (.reg .rcx), .shift .shl .r9 16, .shift .shr .rcx 48,
    .mov .r10 (.reg .rdx), .shift .shl .r10 48, .alu .or .r10 (.reg .rcx), .shift .shr .rdx 16,
    .mov .r11 (.reg .r14), .shift .shl .r11 16, .shift .shr .r14 48]

/-- Its even limbs as words. -/
def packE (l : Nat) : List Instr :=
  [.mov .r8 (.mem (sc (la ST l 0))), .mov .r9 (.mem (sc (la ST l 2))), .mov .r10 (.reg .r9), .shift .shl .r9 32, .shift .shr .r10 32,
    .mov .r11 (.mem (sc (la ST l 4))), .mov .r12 (.mem (sc (la ST l 6))), .mov .r13 (.reg .r12), .shift .shl .r12 32, .shift .shr .r13 32]

/-- The limbs of lane `l` of slot `ST`, below `2^49`, reduced into the words at `o`. -/
def pack (M : Mod) (l o : Nat) : List Instr :=
  packO l ++ stores [.r8, .rax, .r9, .r10, .rdx, .r11] o ++ packE l ++
  chain .add .adc [.r8, .r9, .r10, .r11, .r12, .r13] o ++ [.alu .adc .r14 (.imm 0)] ++
  csub M [.r8, .r9, .r10, .r11, .r12, .r13] .r14 ++ stores [.r8, .r9, .r10, .r11, .r12, .r13] o

/-- `R` from the accumulator, `(4 X, 8 Y, 2 Z)` in Montgomery's form (`r2 = 2 R² mod p`). -/
def outR (K : JacWinCfg) (r2 : Nat) (a : Vec := .ifma)
    (f : String → Prog isa → Prog isa := fun _ c => c) : Prog isa :=
  .seq (f "result" (.block (out1 8 SLOTS a ++ carE a ++ save ST a ++ [.vop .vzeroupper] ++ pack K.M 0 K.R.x ++ pack K.M 1 K.R.y ++
    pack K.M 2 K.R.z ++ setConst K.M.n K.D.y r2)))
    (fprogB K.M [.mul K.R.x K.R.x K.D.y, .mul K.R.y K.R.y K.D.y, .mul K.R.z K.R.z K.D.y])

/-- The blocks' constants. -/
def consts : Prog isa :=
  .call (match a with | .ifma => "vg_p384_consts_ifma" | .avx2 => "vg_p384_consts_avx2") (.block (setConst (kw a).length KB (knum a)))

/-- `rdx` at byte `o + 256 rbx` of the working space. -/
def tptr (o : Nat) : List Instr :=
  [.mov .rdx (.reg .rbx), .shift .shl .rdx 8, .alu .add .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 o))]

/-- Slot `ST` to where `rdx` is. -/
def tput : List Instr := (List.range 8).flatMap fun i => [a.lds 8 SLOTS a.cp ST i, a.stm (at_ .rdx (32 * i)) a.cp]

/-- Slot `ST` from where `rdx` is. -/
def tget : List Instr := (List.range 8).flatMap fun i => [a.ldm a.cp (at_ .rdx (32 * i)), a.sts 8 SLOTS ST i a.cp]

/-- `2 P` and `P` with one `Z`, from `(x, y, 0, 1)`. -/
def tdbl : Prog isa :=
  .seq (sqr4 a) <| .seq (.block (tdbl1 8 SLOTS a)) <| .seq (mul4 a) <| .seq (.block (tdbl2 8 SLOTS a)) <| .seq (mul4 a) (.block (tdbl3 8 SLOTS a))

/-- `2 P` and the next sum. -/
def tadd : Prog isa := .seq (mul4 a) <| .seq (.block (tadd1 8 SLOTS a)) <| .seq (mul4 a) (.block (tadd2 8 SLOTS a))

/-- The sums `3 P`, `5 P`, …, of which there are `n`, each as `[X, Y, u, _]` where its `Z` is the one before's times `u`,
256 bytes each from `K.tbl`. -/
def tfwd (K : JacWinCfg) (n : Nat) (a : Vec := .ifma)
    (f : String → Prog isa → Prog isa := fun _ c => c) : Prog isa :=
  .seq (.block ((List.range 8).map fun i => a.lds 8 SLOTS i SE i)) <| .seq (f "table_double" (tdbl a)) <| .seq (.block [.alu32 .xor .rbx (.reg .rbx)]) <|
  .loop (.seq (f "table_add" (tadd a)) (.block (tptr K.tbl ++ tput a ++ [.alu .add .rbx (.imm 1), .alu .cmp .rbx (.imm (BitVec.ofNat 32 n))]))) .ne

/-- The two coordinates at `D` to entry `rbx + 2` of the table. -/
def tent (K : JacWinCfg) : List Instr :=
  [.mov .rdx (.reg .rbx), .shift .shl .rdx 8, .mov .rax (.reg .rbx), .shift .shl .rax 4, .alu .sub .rdx (.reg .rax),
    .alu .add .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 (K.ent 2 0)))] ++
  (List.range 12).flatMap fun i => [.mov .rax (.mem (sc (K.D.x + 8 * i))), .store (at_ .rdx (8 * i)) .rax]

/-- A sum in affine coordinates. -/
def taff : Prog isa := .seq (.block (tback1 8 SLOTS a)) <| .seq (mul4 a) <| .seq (.block (tback2 8 SLOTS a)) (mul4 a)

/-- The sums in affine coordinates, the last first, from the inverse of the last's `Z` in lane 0 of slot `SE`. The entry
of a sum is written over sums that were already read. -/
def tback (K : JacWinCfg) (n : Nat) (a : Vec := .ifma)
    (f : String → Prog isa → Prog isa := fun _ c => c) : Prog isa :=
  .seq (.block [.mov32 .rbx (.imm (BitVec.ofNat 32 n))]) <|
  .loop (f "table_entry" <| .seq (.block ([.alu .sub .rbx (.imm 1)] ++ ptr ++ tptr K.tbl ++ tget a)) <| .seq (taff a) <|
    .block (carE a ++ save ST a ++ [.vop .vzeroupper] ++ pack K.M 0 K.D.x ++ pack K.M 1 K.D.y ++ tent K ++ [.alu .test .rbx (.reg .rbx)])) .ne

/-- The table of `P`, `3 P`, …, `(2 n + 1) P` in affine coordinates and not in Montgomery's form (`ri = R⁻¹ mod p`). -/
def vtab (K : JacWinCfg) (n : Nat) (inv : Prog isa) (ri : Nat) (a : Vec := .ifma)
    (f : String → Prog isa → Prog isa := fun _ c => c) : Prog isa :=
  .seq (.block (setConst K.M.n K.D.y 1)) <|
  .seq (fprogB K.M [.mul K.R.x K.P.x K.D.y, .mul K.R.y K.P.y K.D.y]) <| .seq (consts a) <|
  .seq (.block (ptr ++ zeroE a ++ entry K.R.x ++ [.mov32 .rax (.imm 1), .store (sc (la SE 3 0)) .rax])) <| .seq (tfwd K n a f) <|
  .seq (f "table_z" (.block (tz 8 SLOTS a ++ carE a ++ save ST a ++ [.vop .vzeroupper] ++ pack K.M 0 K.R.z))) <|
  .seq inv <| .seq (.block (setConst K.M.n K.D.y ri)) <| .seq (fprogB K.M [.mul K.E.x K.E.x K.D.y]) <| .seq (consts a) <|
  .seq (.block (limbs6 K.E.x 0)) <| .seq (tback K n a f) (.block (copy 12 (K.ent 1 0) K.R.x))

/-- `[k]P` into `R`, in projective coordinates. -/
def vwindow (K : JacWinCfg) (inv : Prog isa) (r2 ri : Nat) (a : Vec := .ifma)
    (f : String → Prog isa → Prog isa := fun _ c => c) : Prog isa :=
  .seq (vtab K 15 inv ri a f) <| .seq (first K a) <| .seq (.loop (step K a f) .ne) <| .seq (outR K r2 a f) <|
  .seq (.block K.tc.outFix) (coldB K.coldFn K.M K.tc.outOps)

end

end VG.Impl.Fe48.X86_64.P384
