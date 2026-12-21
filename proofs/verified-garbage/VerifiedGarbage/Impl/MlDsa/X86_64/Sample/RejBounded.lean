module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.Common
public import VerifiedGarbage.Impl.MlKem.X86_64.Cbd
public import VerifiedGarbage.Impl.MlKem.X86_64.Sample4

/-!
# ML-DSA on x86-64: `vg_mldsa_rej_bounded_poly`

`rejBoundedShort(seed = rdi, eta = esi, a = rdx, scratch = rcx, ready = r8d)
-> eax` (see `Common.lean` for the layout) squeezes 272 bytes of SHAKE256 of
the 66 bytes of the seed (2 blocks) to `scratch + 840`, unless `ready` says
that they and the Keccak state are there (`Streams4.lean`), and samples from
them in two steps, neither of which branches on a half-byte:

1. `rbLoop` copies the half-bytes that `CoeffFromHalfByte` accepts (`b < 15`
   for `η = 2`, `b < 9` for `η = 4`), each to a word of the list at
   `r9 = scratch + 1384`, in their order. It stores every half-byte at the end
   of the list, `rdi` words long, and then makes the list longer by the carry
   of the comparison with the bound (`rbNib`), so that the next half-byte
   overwrites one that is not accepted. Each iteration takes a few bytes
   (`u`), and the loop ends once there are 256 half-bytes, or no more bytes:
   the list has at most 255 half-bytes before an iteration, and so at most
   263 after it. With AVX2, `rbLoopY` takes 8 bytes at a time, moving the
   accepted half-bytes of each 4 together with `vpshufb`, as ML-KEM's sampler
   does its coefficients (at most 271 half-bytes).
2. `rbExpand` makes the first 256 half-bytes `b` coefficients, eight at a time:
   `η - (b mod 5)` or `η - b`, modulo `q`, to the 256 doublewords at `a`.

If the 272 bytes have fewer than 256 half-bytes to accept, `rbMore` squeezes
272 more of the same stream, to 544 (4 blocks; the least bound of FIPS 204
Appendix C is 481 bytes, the contract's largest 1088), and continues the list
with theirs. Each `η` has its own code (`rbShort η`, chosen by a branch on the
public `η`). It returns whether there are 256 coefficients.

The addresses of the stores and the number of iterations depend only on which
half-bytes are accepted, which the contract lets it leak, not on the
coefficients.
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86_64.Sample

open VG.X86_64
open VG.Impl.MlKem.X86_64 (at_ xb xmov bcast)
open VG.Impl.MlKem.X86_64.Sample4 (vputA vputB)
open VG.Impl.Sha3.X86_64.X4 (vb)

/-- The half-bytes `CoeffFromHalfByte` accepts: those less than this. -/
def rbBound : Nat → BitVec 32
  | 2 => 15
  | _ => 9

/-- Where the accepted half-bytes are kept, in `scratch`. -/
def oNib : Nat := 1384

/-- The half-byte `r` to the end of the list, kept there if it is accepted. -/
def rbNib (η : Nat) (r : Reg) : List Instr :=
  [.store16 { base := .r9, index := some .rdi, scale := 2 } r, .alu32 .cmp r (.imm (rbBound η)), .alu .adc .rdi (.imm 0)]

/-- The low half-byte of byte `k` of the iteration in `rdx`, and the high one in `rax`. -/
def rbLoad (k : Nat) : List Instr :=
  [.movzx8 .rax (at_ .rsi k), .mov32 .rdx (.reg .rax), .alu32 .and .rdx (.imm 15), .shift32 .shr .rax 4]

/-- The two half-bytes of byte `k` of the iteration. -/
def rbByte (η k : Nat) : Prog isa :=
  .seq (.block (rbLoad k)) (.seq (.block (rbNib η .rdx)) (.block (rbNib η .rax)))

/-- The half-bytes of the `n` bytes from byte `k` of the iteration. -/
def rbBytes (η : Nat) : Nat → Nat → Prog isa
  | 0, _ => .block []
  | n + 1, k => .seq (rbByte η k) (rbBytes η n (k + 1))

/-- `u` bytes less, with ZF set if there are 256 half-bytes or no more bytes. -/
def rbEnd (u : Nat) : List Instr :=
  [.alu .sub .rcx (.imm (BitVec.ofNat 32 u)), .alu .cmp .rdi (.imm 256), .alu .sbb .rax (.reg .rax),
    .alu .and .rax (.reg .rcx)]

/-- The step over `u` bytes, with ZF set if there are 256 half-bytes or no more bytes. -/
def rbStepEnd (u : Nat) : List Instr := .alu .add .rsi (.imm (BitVec.ofNat 32 u)) :: rbEnd u

/-- The accepted half-bytes of the `rcx` bytes at `rsi`, until there are 256, `u` bytes at a time. -/
def rbLoop (η u : Nat) : Prog isa := .loop (.seq (rbBytes η u 0) (.block (rbStepEnd u))) .ne

/-- The constants of `rbCandY`, four quadwords each: the `vpshufb` mask that puts
byte `4 l + i` in words `2i` and `2i + 1` of lane `l`, then 15 and 9 in every word. -/
def rbTblY : List (BitVec 64) :=
  [0x8001800180008000, 0x8003800380028002, 0x8005800580048004, 0x8007800780068006] ++
    List.replicate 4 0x000F000F000F000F ++ List.replicate 4 0x0009000900090009

def rbTblName : String := "VG_MLDSA_BOUNDED_TBL"

/-- The row of `rbTblY` that has `rbBound η`. -/
def rbRow : Nat → Nat
  | 2 => 32
  | _ => 64

/-- The constants of `rbCandY`, and the address of the table of `vputA` and `vputB`. -/
def rbConstsY (η : Nat) : List Instr :=
  [.leaSym .r11 rbTblName, .vmovdquTbl .xmm8 (at_ .r11 0) rbTblName rbTblY,
    .vmovdquTbl .xmm9 (at_ .r11 32) rbTblName rbTblY, .vmovdquTbl .xmm10 (at_ .r11 (rbRow η)) rbTblName rbTblY,
    .leaSym .r11 Impl.MlKem.X86_64.Sample4.tblName]

/-- The 16 half-bytes of the 8 bytes at `rsi` in the words of `ymm0`, and in `eax` the masks of those
accepted, as `Sample4.vcand` gives them. -/
def rbCandY : List Instr :=
  [.vbroadcasti128 .xmm0 (at_ .rsi 0), vb .vpshufb .xmm0 .xmm0 .xmm8,
    .vop (.vshift .psrlw .l256 .xmm1 .xmm0 4), .vop (.vpblendw .l256 .xmm0 .xmm0 .xmm1 0xAA),
    vb .vpand .xmm0 .xmm0 .xmm9, vb .vpcmpgtw .xmm1 .xmm10 .xmm0, vb .vpacksswb .xmm1 .xmm1 .xmm1,
    .vpmovmskb .l256 .rax .xmm1]

/-- `rbLoop` with AVX2, 8 bytes at a time: an iteration stores the 16 half-bytes' accepted ones at the
end of the list, those of each 4 bytes with eight words (`vputA`, `vputB`). -/
def rbLoopY (η : Nat) : Prog isa :=
  .seq (.block (rbConstsY η)) (.seq
    (.loop (.seq (.block rbCandY) (.seq (.block (vputA .r9)) (.seq (.block (vputB .r9 8)) (.block (rbEnd 8))))) .ne)
    (.block [.vop .vzeroupper]))

/-- The pointers and the count of `rbLoop`, for the 272 bytes at `scratch + off`. -/
def rbArgs (off : Nat) : List Instr :=
  [.mov .rsi (.reg .rbx), .alu .add .rsi (.imm (BitVec.ofNat 32 off)), .mov .r9 (.reg .rbx),
    .alu .add .r9 (.imm (BitVec.ofNat 32 oNib)), .mov32 .rcx (.imm 272)]

/-- Squeeze 272 more bytes of the same stream, and continue the list. -/
def rbMore (η : Nat) : Prog isa :=
  .seq (.block saveCount) (.seq (squeezeMore 136 1112 272)
    (.seq (.block (rbArgs 1112 ++ ([.mov .rdi (.mem (at_ .rbx 2016))] : List Instr))) (rbLoop η 1)))

/-- `xmm0 ← xmm0 - s` in the words that are more than `g`. -/
def rbSub (g s : XReg) : List Instr := [xmov .xmm1 .xmm0, xb .pcmpgtw .xmm1 g, xb .pand .xmm1 s, xb .psubw .xmm0 .xmm1]

/-- The constants of `rbExpand` in every word. -/
def rbConsts : Nat → List Instr
  | 2 => bcast .xmm4 0x00020002 ++ bcast .xmm5 0xE001E001 ++ bcast .xmm6 0x007F007F ++
      bcast .xmm7 0x00090009 ++ bcast .xmm8 0x000A000A ++ bcast .xmm9 0x00040004 ++ bcast .xmm10 0x00050005
  | _ => bcast .xmm4 0x00040004 ++ bcast .xmm5 0xE001E001 ++ bcast .xmm6 0x007F007F

/-- `xmm0 ← xmm0 mod 5` for `η = 2`. -/
def rbMod : Nat → List Instr
  | 2 => rbSub .xmm7 .xmm8 ++ rbSub .xmm9 .xmm10
  | _ => []

/-- `η - xmm0` modulo `q`: the low words in `xmm1`, the high ones in `xmm2`. -/
def rbEta : List Instr :=
  [xmov .xmm1 .xmm4, xb .psubw .xmm1 .xmm0, xmov .xmm2 .xmm1, .xop (.shift .psraw .xmm2 15), xmov .xmm3 .xmm2,
    xb .pand .xmm3 .xmm5, xb .paddw .xmm1 .xmm3, xb .pand .xmm2 .xmm6]

/-- Eight half-bytes at `rsi` to coefficients at `rdx`. -/
def rbExpandBody (η : Nat) : List Instr :=
  ([.movdquLoad .xmm0 (at_ .rsi 0)] : List Instr) ++ rbMod η ++ rbEta ++
    ([xmov .xmm0 .xmm1, xb .punpcklwd .xmm0 .xmm2, xb .punpckhwd .xmm1 .xmm2, .movdquStore (at_ .rdx 0) .xmm0,
      .movdquStore (at_ .rdx 16) .xmm1, .alu .add .rsi (.imm 16), .alu .add .rdx (.imm 32), .alu .sub .rcx (.imm 1)] :
      List Instr)

/-- The first 256 half-bytes to the coefficients at `rbp`. -/
def rbExpand (η : Nat) : Prog isa :=
  .seq (.block (rbConsts η ++ ([.mov .rsi (.reg .rbx), .alu .add .rsi (.imm (BitVec.ofNat 32 oNib)), .mov .rdx (.reg .rbp),
      .mov32 .rcx (.imm 32)] : List Instr)))
    (.loop (.block (rbExpandBody η)) .ne)

/-- Save the ordinary sampler layout. -/
def rbShortPro : List Instr :=
  [.alu32 .cmp .r8 (.imm 0), .store (at_ .rcx 2024) .rbx, .store (at_ .rcx 2032) .rbp, .store (at_ .rcx 2040) .r12,
    .mov .rbx (.reg .rcx), .mov .rbp (.reg .rdx), .mov .rcx (.reg .rdi), .mov32 .r8 (.imm 66)]

/-- The first 272 bytes of output, unless they are there. -/
def rbStream : Prog isa := .ite .e (spongeStream 136 272) (.block [.mov32 .r12 (.imm 136)])

/-- The sampler for `η`, with the first loop `first`. -/
def rbShort (first : Prog isa) (η : Nat) : Prog isa :=
  .seq (.block rbShortPro) (.seq rbStream
    (.seq (.block (rbArgs 840 ++ ([.alu32 .xor .rdi (.reg .rdi)] : List Instr))) (.seq first
      (.seq (.block [.alu .cmp .rdi (.imm 256)]) (.seq (.ite .b (rbMore η) (.block []))
        (.seq (rbExpand η) (.block (retJ ++ epi))))))))

/-- The sampler with the first loop `first η`. -/
def rejBoundedWith (first : Nat → Prog isa) : Prog isa :=
  .seq (.block [.alu32 .cmp .rsi (.imm 2)]) (.ite .e (rbShort (first 2) 2) (rbShort (first 4) 4))

def rejBoundedShort : Prog isa := rejBoundedWith fun η => rbLoop η 4

def rejBoundedAvx2 : Prog isa := rejBoundedWith rbLoopY

end VG.Impl.MlDsa.X86_64.Sample
