module

public import VerifiedGarbage.Impl.MlKem.X86_64.Avx512

/-!
# ML-KEM on x86-64: `vg_mlkem16_cbd2_avx512`

`vg_mlkem16_cbd2` (`Cbd16.lean`) on 16 bytes at a time, 32 coefficients: `vpermw` puts the 16 bits with each nibble in a
word, `vpsrlvw` moves the nibble to the bottom of the word, and a second `vpermw` looks up its coefficient in a register of
32 words, of which it reads the one its index's low 5 bits name: each nibble's coefficient is there twice. Every address
and branch depends only on the pointers.
-/

@[expose] public section

namespace VG.Impl.MlKem.X86_64.Z

open VG VG.X86_64

/-- Sixteen bytes to 32 coefficients. -/
def cbdStep : List Instr :=
  [.vmovdquLoad .l128 .xmm0 (at_ .rdi 0), .zop (.vpermw .xmm0 .xmm1 .xmm0), .zop (.vpsrlvw .xmm0 .xmm0 .xmm2), .zop (.vpermw .xmm0 .xmm0 .xmm3),
    .vmovdqu32Store (at_ .rsi 0) .xmm0, .alu .add .rdi (.imm 16), .alu .add .rsi (.imm 64)]

/-- `vg_mlkem16_cbd2_avx512(b = rdi, f = rsi)`. -/
def cbd16 : Prog isa :=
  .seq (.block [.leaSym .r9 zTbl, zrow .xmm1 165, zrow .xmm2 166, zrow .xmm3 167])
    (.seq (rcxLoop 8 cbdStep) (.block [.vop .vzeroupper]))

end VG.Impl.MlKem.X86_64.Z
