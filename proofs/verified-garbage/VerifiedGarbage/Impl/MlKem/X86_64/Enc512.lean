module

public import VerifiedGarbage.Impl.MlKem.X86_64.Dec512

/-!
# ML-KEM on x86-64: K-PKE encryption with AVX-512

`vg_mlkem*_kpke_encrypt(ct = rdi, a = rsi, t = rdx, r = rcx, m = r8, scratch = r9)` (`encrypt`,
of the contract of `Kpke16.lean`'s) on polynomials of words, 32 coefficients at a time:

1. `e₂ + μ` in place (`muStep`);
2. `NTT(y[j])` as the second factor of products, to `scratch + 1024 j` (`nttGB`, `Avx512.lean`);
3. `NTT⁻¹` of the `k + 1` sums of products to the next 1024 bytes each (`row12`, with `t̂` decoded as it is read, then
   `row`), that of `v` first;
4. `c₁` and `c₂` (`cStep`): the sums of those and of `e₁` and `e₂ + μ`, compressed and packed.

`Compress_d(x)` is `(2ᵈ x + 1664 - ρ) / q` for `ρ = (2ᵈ x + 1664) mod q`, so it is `(1664 - ρ) q⁻¹ mod 2ᵈ`, for which the
words are wide enough.
-/

@[expose] public section

namespace VG.Impl.MlKem.X86_64.Z

open VG VG.X86_64

/-! ## `e₂ + μ` -/

/-- The bytes of `m`, and the constants of `muStep`. -/
def muRows : List Instr :=
  [.vmovdquLoad .l256 .xmm1 (at_ .r8 0), zrow .xmm2 160, zrow .xmm3 80, zrow .xmm4 161, zrow .xmm5 82, zrow .xmm6 81]

/-- 32 coefficients. -/
def muStep : List Instr :=
  [pw .xmm0 .xmm2 .xmm1, zb .vpmullw .xmm0 .xmm0 .xmm4, zb .vpmulhw .xmm0 .xmm0 .xmm5, zb .vpandq .xmm0 .xmm0 .xmm6,
    .vmovdqu32Load .xmm7 (at_ .rax 0), zb .vpaddw .xmm0 .xmm0 .xmm7, .vmovdqu32Store (at_ .rax 0) .xmm0,
    zb .vpaddw .xmm2 .xmm2 .xmm3, .alu .add .rax (.imm 64)]

/-! ## Compression -/

/-- The first row of the table for `Compress_d`. -/
def cRow (d : Nat) : Nat := if d = 10 then 118 else if d = 11 then 128 else if d = 4 then 138 else 148

/-- The constants of `cStep`. -/
def cRows (d : Nat) : List Instr :=
  [zrow .xmm12 (cRow d), zrow .xmm4 (cRow d + 1), zrow .xmm5 (cRow d + 2), zrow .xmm8 (cRow d + 3), zrow .xmm9 (cRow d + 4),
    zrow .xmm10 (cRow d + 5), zrow .xmm11 (cRow d + 6), zrow .xmm6 79, zrow .xmm7 83, zrow .xmm14 82,
    .movImm64 .rax (BitVec.ofNat 64 (2 ^ (4 * d) - 1))] ++ if d < 10 then [zrow .xmm13 (154 + d)] else []

/-- `Compress_d` of the words of `xmm0`. -/
def comp : List Instr :=
  [zb .vpaddw .xmm0 .xmm0 .xmm12] ++ mt .xmm0 .xmm1 .xmm4 .xmm5 ++
  [zb .vpmulhw .xmm1 .xmm0 .xmm14, zb .vpandq .xmm1 .xmm1 .xmm15, zb .vpaddw .xmm0 .xmm0 .xmm1,
    zb .vpsubw .xmm0 .xmm6 .xmm0, zb .vpmullw .xmm0 .xmm0 .xmm7, zb .vpandq .xmm0 .xmm0 .xmm8]

/-- The values in `xmm0` next to each other in `xmm1`, with the rows `o` on (`prows`). -/
def pack (o : Nat) : List Instr :=
  [zrow .xmm1 o, zrow .xmm2 (o + 1), zrow .xmm3 (o + 2), pw .xmm1 .xmm1 .xmm0, pw .xmm2 .xmm2 .xmm0, pw .xmm3 .xmm3 .xmm0,
    .zop (.vpsrlvw .xmm1 .xmm1 .xmm9), zb .vpmullw .xmm2 .xmm2 .xmm10, zb .vpmullw .xmm3 .xmm3 .xmm11, zb .vporq .xmm1 .xmm1 .xmm2,
    zb .vporq .xmm1 .xmm1 .xmm3]

/-- 32 coefficients of the sum of the polynomials at `rdi` and `rdx` to `4d` bytes at `r11`. -/
def cStep (d : Nat) : List Instr :=
  [.vmovdqu32Load .xmm0 (at_ .rdi 0), .vmovdqu32Load .xmm1 (at_ .rdx 0), zb .vpaddw .xmm0 .xmm0 .xmm1] ++ comp ++
  (if d < 10 then [zb .vpmaddwd .xmm0 .xmm0 .xmm13] else []) ++ pack (cRow d + 7) ++
  [.kStore8 (at_ .r11 0) .rax .xmm1, .alu .add .rdi (.imm 64), .alu .add .rdx (.imm 64), .alu .add .r11 (.imm (BitVec.ofNat 32 (4 * d)))]

/-- `vg_mlkem*_kpke_encrypt(ct = rdi, a = rsi, t = rdx, r = rcx, m = r8, scratch = r9)`. -/
def encrypt (k du dv : Nat) : Prog isa :=
  .seq (.block ([.mov .r11 (.reg .r9)] ++ pro ++ muRows ++
    [.mov .r8 (.reg .r11), .mov .rax (.reg .rcx), .alu .add .rax (.imm (BitVec.ofNat 32 (1024 * k)))])) <|
  .seq (r10Loop 8 (.block muStep)) <|
  .seq (r10Loop k nttGB) <|
  .seq (.block (sRows ++ [.mov .r10 (.reg .rcx), .mov .rax (.reg .rdi), .mov .rdi (.reg .r11), .mov .r11 (.reg .rax)])) <|
  .seq (row12 k) <|
  .seq (.block [.alu .add .rdi (.imm 1024), .mov .rdx (.reg .r10)]) <|
  .seq (r10Loop k (.seq (row (512 * k) k) (.block [.alu .add .rdi (.imm 1024), .alu .add .rsi (.imm 512)]))) <|
  .seq (.block [.alu .sub .rdi (.imm (BitVec.ofNat 32 (1024 * (k + 1))))]) <|
  .seq (r10Loop (k + 1) (.seq nttInvWB (.block [.alu .add .rdi (.imm 1024)]))) <|
  .seq (.block ([.alu .sub .rdi (.imm (BitVec.ofNat 32 (1024 * k)))] ++ cRows du)) <|
  .seq (r10Loop k (.seq (rcxLoop 8 (cStep du)) (.block [.alu .add .rdi (.imm 512)]))) <|
  .seq (.block ([.alu .sub .rdi (.imm (BitVec.ofNat 32 (1024 * (k + 1))))] ++ cRows dv)) <|
  .seq (rcxLoop 8 (cStep dv))
    (.block [.vop .vzeroupper])

end VG.Impl.MlKem.X86_64.Z
