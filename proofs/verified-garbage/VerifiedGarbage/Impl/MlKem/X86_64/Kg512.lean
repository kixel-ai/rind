module

public import VerifiedGarbage.Impl.MlKem.X86_64.Enc512

/-!
# ML-KEM on x86-64: K-PKE key generation with AVX-512

`vg_mlkem*_kpke_keygen(ek = rdi, dk = rsi, a = rdx, se = rcx, scratch = r8)` (`keygen`, of the
contract of `Kpke16.lean`'s) on polynomials of words, 32 coefficients at a time:

1. `NTT(s[j])` as the second factor of products (`nttGB`, `Avx512.lean`), and `NTT(e[j])`
   (`nttWB`), each 1024 bytes after the last;
2. `ByteEncode₁₂(ŝ[j])` to `dk` (`dkStep`), from the half of the factor that is `2¹⁶ ŝ[j]` with
   each pair of coefficients swapped;
3. each row of `Â ŝ` (`row`), and with `ê` added its `ByteEncode₁₂` to `ek` (`ekStep`).

`kgNtt` is 1 and 2, and `kgRow` a row of 3, for a caller that generates `ek` a row at a time
(`KpkeKgRows.lean`).
-/

@[expose] public section

namespace VG.Impl.MlKem.X86_64.Z

open VG VG.X86_64

/-- Register `b` of a polynomial to `o`. -/
def outW (o : Reg) (b : Nat) (m : Regs) : List Instr × Regs := ([.vmovdqu32Store (at_ o (64 * b)) (m.at b)], m)

/-- `NTT` of the polynomial of words at `p`, to `o`, in `(-8q, 8q)`. -/
def nttW (p o : Reg) : List Instr := load8 p ++ (pieces regs0 (nttL ++ (List.range 8).map (outW o))).1

/-- A polynomial of words at `[rcx]` to its transform at `[r11]`, and the next ones. -/
def nttWB : Prog isa := .block (nttW .rcx .r11 ++ [.alu .add .rcx (.imm 512), .alu .add .r11 (.imm 1024)])

/-- The constants of `put12`, with the row `z` of the zeta. -/
def pRows (z zn : Nat) : List Instr :=
  [zrow .xmm5 82, zrow .xmm6 162, zrow .xmm7 163, zrow .xmm8 164, zrow .xmm11 z, zrow .xmm12 zn,
    .movImm64 .r9 (BitVec.ofNat 64 (2 ^ 48 - 1))]

/-- The words of `xmm0` times the zeta, as 48 bytes to `o`. -/
def put12 (o : Reg) : List Instr :=
  mt .xmm0 .xmm1 .xmm11 .xmm12 ++
  [zb .vpmulhw .xmm1 .xmm0 .xmm5, zb .vpandq .xmm1 .xmm1 .xmm15, zb .vpaddw .xmm0 .xmm0 .xmm1,
    zb .vpmaddwd .xmm0 .xmm0 .xmm6, zb .vpshufb .xmm0 .xmm0 .xmm7, pw .xmm0 .xmm8 .xmm0,
    .kStore8 (at_ o 0) .r9 .xmm0, .alu .add o (.imm 48)]

/-- 32 coefficients of `ŝ` to `dk`. -/
def dkStep : List Instr :=
  [.vmovdqu32Load .xmm0 (at_ .rsi 512), .zop (.vprold .xmm0 .xmm0 16)] ++ put12 .rdi ++ [.alu .add .rsi (.imm 64)]

/-- `ŝ` as second factors of products (`nttG`) at `rsi`, `ê` at `rdx` and `dk` at `rdi`, from `s` and `e` at `rcx`. -/
def nttP (k : Nat) : Prog isa :=
  .seq (.block ([.mov .r11 (.reg .rsi)] ++ pro)) <|
  .seq (r10Loop k nttGB) <|
  .seq (.block [.mov .r11 (.reg .rdx)]) <|
  .seq (r10Loop k nttWB) <|
  .seq (.block (pRows 82 83)) <|
  r10Loop k (.seq (rcxLoop 8 dkStep) (.block [.alu .add .rsi (.imm 512)]))

/-- 32 coefficients of the sum of the products at `rdi` and of `ê` at `rdx` to `ek`. -/
def ekStep : List Instr :=
  [.vmovdqu32Load .xmm0 (at_ .rdi 0), .vmovdqu32Load .xmm1 (at_ .rdx 0), zb .vpaddw .xmm0 .xmm0 .xmm1] ++ put12 .r11 ++
  [.alu .add .rdx (.imm 64), .alu .add .rdi (.imm 64)]

/-- The constants of `rowP`. -/
def eRows : List Instr := pro ++ [zrow .xmm13 83, zrow .xmm14 84] ++ pRows 9 10

/-- The row of `t̂` of `Â`'s at `rsi`, `ŝ` at `r8` and `ê`'s polynomial at `rdx` to `r11`, with the sum of the products at `rdi`. -/
def rowP (k : Nat) : Prog isa := .seq (row 512 k) (rcxLoop 8 ekStep)

/-- `vg_mlkem*_kpke_keygen_ntt(dk = rdi, s = rsi, e = rdx, se = rcx, scratch = r8)`. -/
def kgNtt (k : Nat) : Prog isa := .seq (nttP k) (.block [.vop .vzeroupper])

/-- `vg_mlkem*_kpke_keygen_row(ek = rdi, a = rsi, s = rdx, e = rcx, scratch = r8)`. -/
def kgRow (k : Nat) : Prog isa :=
  .seq (.block ([.mov .r11 (.reg .rdi), .mov .rdi (.reg .r8), .mov .r8 (.reg .rdx), .mov .rdx (.reg .rcx)] ++ eRows)) <|
  .seq (rowP k) (.block [.vop .vzeroupper])

/-- `vg_mlkem*_kpke_keygen(ek = rdi, dk = rsi, a = rdx, se = rcx, scratch = r8)`. -/
def keygen (k : Nat) : Prog isa :=
  .seq (.block [.mov .rax (.reg .rdi), .mov .rdi (.reg .rsi), .mov .rsi (.reg .r8), .mov .r8 (.reg .rdx), .mov .rdx (.reg .rsi),
    .alu .add .rdx (.imm (BitVec.ofNat 32 (1024 * k)))]) <|
  .seq (nttP k) <|
  .seq (.block ([.mov .r11 (.reg .rax), .mov .rdi (.reg .rsi), .alu .add .rdi (.imm (BitVec.ofNat 32 (1024 * k))), .mov .rax (.reg .rsi),
    .alu .sub .rax (.imm (BitVec.ofNat 32 (1024 * k))), .mov .rsi (.reg .r8), .mov .r8 (.reg .rax)] ++ eRows)) <|
  .seq (r10Loop k (.seq (rowP k) (.block [.alu .add .rdx (.imm 512), .alu .sub .rdi (.imm 512),
    .alu .add .rsi (.imm (BitVec.ofNat 32 (512 * k)))])))
    (.block [.vop .vzeroupper])

end VG.Impl.MlKem.X86_64.Z
