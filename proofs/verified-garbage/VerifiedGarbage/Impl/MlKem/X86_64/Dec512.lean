module

public import VerifiedGarbage.Impl.MlKem.X86_64.Avx512

/-!
# ML-KEM on x86-64: K-PKE decryption with AVX-512

`vg_mlkem*_kpke_decrypt(m = rdi, s = rsi, ct = rdx, scratch = rcx)` (`decrypt`,
of the contract of `Kpke16.lean`'s) on polynomials of words, 32 coefficients at a time:

1. `u'` to `scratch` (`uStep`): the fields of `d_u` bits of the ciphertext, moved to words
   and to their low bits (`fld`), and decompressed by two high products;
2. `NTT(u'[j])` as the second factor of products, to `scratch + 2048 + 1024 j` (`nttGB`, `Avx512.lean`);
3. `w = NTT⁻¹(ŝ^⊺ ∘ NTT(u'))` to `scratch + 2048 + 1024 k`, with `ŝ` decoded as it is read (`row12`, `nttInvW`);
4. `m` (`mStep`): `v'` decompressed by a table, less `w`, each coefficient a bit: whether it is closer to `q/2` than to 0.

It loads 64 bytes of the ciphertext or of `ŝ` at a time, never past their end: the rows of `fld` select the bytes wanted.
-/

@[expose] public section

namespace VG.Impl.MlKem.X86_64.Z

open VG VG.X86_64

def pw (d i a : XReg) : Instr := .zop (.vpermw d i a)

/-- The 32 values of the 64 bytes at `m` in the low bits of the words of `x`,
under other bits; `A`, `B`, `S` and `M` are their rows (`frows`), and `t` is a temporary. -/
def fld (x t A B S M : XReg) (m : MemOp) : List Instr :=
  [.vmovdqu32Load t m, pw x A t, pw t B t, .zop (.vpsrlvw x x S), zb .vpmullw t t M, zb .vporq x x t]

/-! ## `u'` -/

/-- 32 coefficients of `u'`. -/
def uStep (d : Nat) : List Instr :=
  fld .xmm0 .xmm1 .xmm2 .xmm3 .xmm4 .xmm5 (at_ .rdx 0) ++
    [zb .vpmullw .xmm0 .xmm0 .xmm6, zb .vpmulhw .xmm0 .xmm0 .xmm7, zb .vpmulhw .xmm0 .xmm0 .xmm8, zb .vpsubw .xmm0 .xmm9 .xmm0,
      .vmovdqu32Store (at_ .rcx 0) .xmm0, .alu .add .rdx (.imm (BitVec.ofNat 32 (4 * d))), .alu .add .rcx (.imm 64)]

def uRows (d : Nat) : List Instr :=
  let o := if d = 10 then 85 else 90
  [zrow .xmm2 o, zrow .xmm3 (o + 1), zrow .xmm4 (o + 2), zrow .xmm5 (o + 3), zrow .xmm6 (o + 4), zrow .xmm7 111, zrow .xmm8 112,
    zb .vpxord .xmm9 .xmm9 .xmm9]

/-! ## `ŝ` -/

def sRows : List Instr :=
  [zrow .xmm5 105, zrow .xmm6 106, zrow .xmm7 109, zrow .xmm8 110, zrow .xmm9 107, zrow .xmm10 108, zrow .xmm11 113,
    zrow .xmm13 83, zrow .xmm14 84]

/-- 32 coefficients of `ŝ[j]`, less `q`, to `xmm0`. -/
def sLd (j : Nat) : List Instr :=
  (if j = 0 then fld .xmm0 .xmm1 .xmm5 .xmm6 .xmm9 .xmm10 (at_ .rdx 0)
    else fld .xmm0 .xmm1 .xmm7 .xmm8 .xmm9 .xmm10 (at_ .rdx (384 * j - 16))) ++
  [zb .vpandq .xmm0 .xmm0 .xmm11, zb .vpsubw .xmm0 .xmm0 .xmm15]

def row12 (k : Nat) : Prog isa :=
  rowLoop ((List.range k).flatMap (fun j => sLd j ++ term .r8 (1024 * j) (j == 0)) ++
    sumOut .rdi ++ [.alu .add .rdx (.imm 48)])

/-! ## `m` -/

def outV (p : Reg) (b : Nat) (m : Regs) : List Instr × Regs :=
  let x := m.at b; let t := m.at 8
  ([zb .vpmulhw t x .xmm14, zb .vpandq t t .xmm15, zb .vpaddw x x t, .vmovdqu32Store (at_ p (64 * b)) x], m)

/-- `NTT⁻¹` of the polynomial of words at `p`, in place. -/
def nttInvW (p : Reg) : List Instr :=
  load8 p ++ (pieces regs0 (nttInvL ++ [keep [zrow .xmm14 82]] ++ (List.range 8).map (outV p))).1

def nttInvWB : Prog isa := .block (nttInvW .rdi)

def mRows (d : Nat) : List Instr :=
  let o := if d = 4 then 95 else 100
  [zrow .xmm5 o, zrow .xmm6 (o + 1), zrow .xmm7 (o + 2), zrow .xmm8 (o + 3), zrow .xmm9 (o + 4), zrow .xmm10 114, zrow .xmm11 115,
    zrow .xmm12 116, zrow .xmm13 117, zrow .xmm14 82]

/-- The bits of `m` in the doublewords of `xmm0`, from the coefficients there, less those at `rdi`. -/
def mBits : List Instr :=
  [.vmovdqu32Load .xmm1 (at_ .rdi 0), zb .vpsubw .xmm0 .xmm0 .xmm1,
    zb .vpmulhw .xmm1 .xmm0 .xmm14, zb .vpandq .xmm1 .xmm1 .xmm15, zb .vpaddw .xmm0 .xmm0 .xmm1,
    zb .vpsubw .xmm1 .xmm10 .xmm0, zb .vpsubw .xmm0 .xmm0 .xmm11, zb .vpandq .xmm0 .xmm0 .xmm1, zb .vpmulhw .xmm0 .xmm0 .xmm14,
    pw .xmm0 .xmm12 .xmm0, zb .vpandq .xmm0 .xmm0 .xmm13]

/-- The doublewords of `xmm0` ORed together. -/
def orAll : List Instr :=
  [.zop (.vshufi32x4 .xmm1 .xmm0 .xmm0 0x4E), zb .vporq .xmm0 .xmm0 .xmm1, .zop (.vshufi32x4 .xmm1 .xmm0 .xmm0 0xB1),
    zb .vporq .xmm0 .xmm0 .xmm1, .zop (.vpsrldq .xmm1 .xmm0 8), zb .vporq .xmm0 .xmm0 .xmm1, .zop (.vshift .vpsrlq .xmm1 .xmm0 32),
    zb .vporq .xmm0 .xmm0 .xmm1]

/-- 32 bits of `m`. -/
def mStep (d : Nat) : List Instr :=
  fld .xmm0 .xmm1 .xmm5 .xmm6 .xmm7 .xmm8 { base := .r11, disp := (4 * d : Int) - 64 } ++
  [pw .xmm0 .xmm0 .xmm9] ++ mBits ++ orAll ++
  [.movqR .rax .xmm0, .store32 (at_ .r10 0) .rax, .alu .add .r11 (.imm (BitVec.ofNat 32 (4 * d))), .alu .add .rdi (.imm 64),
    .alu .add .r10 (.imm 4)]

/-- `vg_mlkem*_kpke_decrypt(m = rdi, s = rsi, ct = rdx, scratch = rcx)`. -/
def decrypt (k du dv : Nat) : Prog isa :=
  .seq (.block (pro ++ [.mov .r8 (.reg .rcx), .alu .add .r8 (.imm 2048)] ++ uRows du)) <|
  .seq (r10Loop (8 * k) (.block (uStep du))) <|
  .seq (.block [.alu .sub .rcx (.imm (BitVec.ofNat 32 (512 * k))), .mov .r11 (.reg .r8)]) <|
  .seq (r10Loop k nttGB) <|
  .seq (.block (sRows ++ [.mov .r10 (.reg .rdi), .mov .rdi (.reg .r11), .mov .r11 (.reg .rdx), .mov .rdx (.reg .rsi)])) <|
  .seq (row12 k) <|
  .seq nttInvWB <|
  .seq (.block (mRows dv)) <|
  .seq (rcxLoop 8 (mStep dv))
    (.block [.vop .vzeroupper])

end VG.Impl.MlKem.X86_64.Z
