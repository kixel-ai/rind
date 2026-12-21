module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384Window
public import VerifiedGarbage.Impl.Weierstrass.X86_64.Joint

/-!
# P-384 on x86-64 with AVX512_IFMA or AVX2: the joint multiplication

`jwindow` is `Joint.window` with the accumulator in vectors (`P384.lean`), and
a table of `Q`'s odd multiples in affine coordinates and not in Montgomery's
form (`vtab`). The generator's table is in that form: an entry of it is made
an entry not in it by a product in vectors.

The additions are those of distinct points: where a digit's point is the
accumulator's or its negative, `Z` becomes zero and stays zero, and then
`Joint.window` is run instead, from the start.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P384

open VG.Impl.Rsa.X86_64.CrtIfma (at_)
open VG VG.X86_64 VG.Impl.Mont VG.Impl.Mont.X86_64 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86_64

/-- Where the limbs of `2^-384` are in the working space. -/
def RI : Nat := 6016

section
variable (a : Vec := .ifma)

/-- The accumulator set to the entry in its slot. -/
def jset : Prog isa :=
  .seq (.block ([.alu32 .xor .rax (.reg .rax)] ++ ((List.range 7).map fun i => .store (sc (la SE 3 (i + 1))) .rax) ++
    [.mov32 .rax (.imm 1), .store (sc (la SE 3 0)) .rax] ++ (List.range 8).map fun i => a.lds 8 SLOTS i SE i)) <|
  .seq (sqr4 a) (.block (set1 8 SLOTS a ++ [.mov32 .r15 (.imm 1)] ++ load 8 SLOTS))

/-- The entry in its slot added to the accumulator, or the accumulator set to it if it is the first (`r15` zero). -/
def addOrSet (f : String → Prog isa → Prog isa := fun _ c => c) : Prog isa :=
  .seq (.block [.alu .test .r15 (.reg .r15)]) <| .ite .e (jset a) (f "add" (add a))

/-- The limbs of the words of `x` and `y` where `rdx` is in lanes 0 and 1 of `ymm0`–`ymm7`, those of `y` with the sign in `r9`. -/
def limbsV : List Instr :=
  match a with
  | .ifma => [.eop (.vmovq (v 30) .r9), prm 30 30 1 0 1 1, mk 29 2, mk 28 3, .evLoad (v 27) (at_ .r10 96), pan 28 28 27] ++
    (List.range 8).flatMap fun i =>
      (if i = 7 then [.evBroadcastLoad (v 7) (at_ .rdx 40), .evBroadcastLoad (v 17) (at_ .rdx 88),
          .eop (.shift .vpsrlq (v 7) (v 7) 16), .eop (.shift .vpsrlq (v 17) (v 17) 16)]
       else [.evBroadcastLoad (v i) (at_ .rdx (6 * i)), .evBroadcastLoad (v 17) (at_ .rdx (48 + 6 * i))]) ++
      [bl i 17 29, pan i i 28, .eop (.bin .vpxorq (v i) (v i) (v 30)), psb i i 30]
  | .avx2 => [.vop (.vmovq (yr 10) .r9), .vop (.vpermq (yr 10) (yr 10) 0x51), .vop (.vbin .vpxor .l256 (yr 11) (yr 11) (yr 11)),
      .vmovdquLoad .l256 (yr 9) (at_ .r10 0), .vop (.vpblendd .l256 (yr 9) (yr 9) (yr 11) 0xF0)] ++
    (List.range 8).flatMap fun i =>
      (if i = 7 then [.vmovdquLoad .l256 (yr 7) (at_ .rdx 40), .vmovdquLoad .l256 (yr 8) (at_ .rdx 64),
          .vop (.vshift .psrlq .l256 (yr 7) (yr 7) 16), .vop (.vshift .psrlq .l256 (yr 8) (yr 8) 16)]
       else [.vmovdquLoad .l256 (yr i) (at_ .rdx (6 * i)), .vmovdquLoad .l256 (yr 8) (at_ .rdx (24 + 6 * i))]) ++
      [.vop (.vpermq (yr 8) (yr 8) 0xFC), .vop (.vpblendd .l256 (yr i) (yr i) (yr 8) 0xFC), .vop (.vbin .vpand .l256 (yr i) (yr i) (yr 9)),
        .vop (.vbin .vpxor .l256 (yr i) (yr i) (yr 10)), .vop (.vbin .vpsubq .l256 (yr i) (yr i) (yr 10))]

/-- The limbs of `2^-384` as the second factors. -/
def riY : List Instr :=
  match a with
  | .ifma => (List.range 8).map fun i => .evBroadcastLoad (v (8 + i)) (sc (RI + 8 * i))
  | .avx2 => (List.range 8).flatMap fun i =>
      [.vmovdquLoad .l256 (yr 8) (sc (RI + 32 * (i / 4))), .vop (.vpermq (yr 8) (yr 8) (BitVec.ofNat 8 (85 * (i % 4)))),
        .vmovdquStore .l256 (sc (YS 8 + 32 * i)) (yr 8)]

/-- `ymm0`–`ymm7` to the entry's slot. -/
def saveE : List Instr := (List.range 8).map fun i => a.sts 8 SLOTS SE i i

/-- `rdx` at the entry of the odd multiple of `Q` whose magnitude is in `r8`: `J.tbl + 120 (r8 - 1)`. -/
def qAddr (J : JacWinCfg) : List Instr :=
  [.mov .rdx (.reg .r8), .alu .sub .rdx (.imm 1), .shift .shl .rdx 3, .mov .rcx (.reg .rdx), .shift .shl .rdx 4,
    .alu .sub .rdx (.reg .rcx), .alu .add .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 J.tbl))]

/-- A digit of `Q`'s scalar: one byte, a signed odd magnitude below 16 or zero. -/
def qPass (J : JacWinCfg) (c : Joint.Cfg) (add : Prog isa) (a : Vec := .ifma) : Prog isa :=
  .seq (.block (Naf.digitRead c.K)) <| .ite .e (.block []) <|
  .seq (.block (signMag 8 ++ qAddr J ++ limbsV a ++ saveE a)) add

/-- A digit of the generator's scalar: sixteen bits, a signed magnitude below 256 or zero. -/
def gPass (c : Joint.Cfg) (add : Prog isa) (a : Vec := .ifma) : Prog isa :=
  .seq (.block (Joint.fixedRead c)) <| .ite .e (.block []) <|
  .seq (.block (signMag 16 ++ Joint.fixedAddress c.K.M.n c.tsym true ++ limbsV a ++ riY a)) <|
  .seq (mul4 a) <| .seq (.block (saveE a)) add

/-- A digit of each scalar: the accumulator doubled, and their points added. -/
def jstep (J : JacWinCfg) (c : Joint.Cfg) (add : Prog isa) (a : Vec := .ifma)
    (f : String → Prog isa → Prog isa := fun _ c => c) : Prog isa :=
  .seq (.block [.alu .sub .rbx (.imm 1)]) <| .seq (f "double" (dbl a)) <|
  .seq (qPass J c add a) <| .seq (gPass c add a) (.block [.alu .test .rbx (.reg .rbx)])

/-- The accumulator's slots zero. -/
def zeroA : List Instr := a.pxr 0 :: [SA, SB, ST].flatMap fun f => (List.range 8).map fun i => a.sts 8 SLOTS f i 0

/-- The limbs of `x`, as a number of words. -/
def limbWords (x : Nat) : Nat := (List.range 8).foldl (fun a i => a + 2 ^ (64 * i) * (x / 2 ^ (48 * i) % 2 ^ 48)) 0

/-- What the loop starts from: the limbs of `ri`, the constants' address, no accumulator yet, and the counter. -/
def jinit (c : Joint.Cfg) (ri : Nat) (a : Vec := .ifma) : List Instr :=
  setConst 8 RI (limbWords ri) ++ ptr ++ zeroA a ++ load 8 SLOTS ++
    [.alu32 .xor .r15 (.reg .r15), .mov32 .rbx (.imm (BitVec.ofNat 32 (64 * c.K.M.n + 1)))]

/-- `R = [u]G + [v]Q`, for the scalars at `u` and `v`: in vectors, or where that leaves `Z` zero by `win`. -/
def jwindow (J : JacWinCfg) (c : Joint.Cfg) (inv : Prog isa) (r2 ri u v : Nat) (win : Prog isa)
    (a : Vec := .ifma) (add : Prog isa := addOrSet a)
    (f : String → Prog isa → Prog isa := fun _ c => c) : Prog isa :=
  .seq (vtab J 7 inv ri a f) <| .seq (Joint.prep c u v) <|
  .seq (.block (jinit c ri a)) <|
  .seq (.loop (jstep J c add a f) .ne) <| .seq (outR J r2 a f) <|
  .seq (.block (Jacobian.zeroTest c.K.M.n c.K.R.z)) (.ite .e win (.block []))

end

end VG.Impl.Fe48.X86_64.P384
