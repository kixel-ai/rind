module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Pack.Hint
public import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.RejBounded

/-!
# ML-DSA on x86-64: `vg_mldsa_sample_in_ball`

`sampleInBall(ctilde = rdi, len = rsi, tau = edx, c = rcx, scratch = r8) ->
eax` (see `Common.lean` for the layout) absorbs the `len` bytes of `c̃`, whose
first 136 bytes of SHAKE256 are then in the state, zeroes `c`, and runs
`SampleInBall`'s loop over the 128 bytes after the first 8. Only if they do
not set all `τ` coefficients (they practically always do) does it squeeze 136
more bytes and run the loop over them: 272 bytes in all, where the least bound
of FIPS 204 Appendix C is 221 bytes, and the contract's largest 1088.

In the loop, `rsi` is at the byte `j`, `rdi` = `i` (from `256 - τ`), `r9` the
sign bits not yet used (the first 8 bytes, as a `u64`, shifted right once per
coefficient set), `rcx` counts the bytes down, and `r11` = 0. An iteration does
not branch: it sets `c[i] ← c[j]`, then `c[j] ← ±1` (1, or `q - 1` if the next
sign bit is 1) and increments `i` if `j ≤ i`, and sets `c[j] ← 0` otherwise,
which changes nothing, as `c` is still zero from `c[i]` on. The loop ends when
`i = 256` or no bytes are left. The function returns `i >> 8`: 1 if `i = 256`,
and 0 otherwise.

Its branches and addresses depend on the SHAKE256 output, a function of
`c̃`, which the contract lets it leak.
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86_64.Sample

open VG.X86_64
open VG.Impl.MlKem.X86_64 (at_)

/-- `c[rax]`: `[rbp + 4 rax]`. -/
def cJ : MemOp := { base := .rbp, index := some .rax, scale := 4 }

/-- The 256 coefficients of `c` zeroed. -/
def bZero : Prog isa :=
  .seq (.block [.mov .r9 (.reg .rbp), .mov32 .r10 (.imm 16), .xop (.bin .pxor .xmm0 .xmm0)]) Pack.zeroBlocks

/-- The sign bits in `r9`, `i = 256 - τ`, and the position in the state's output in `r12`. -/
def bSetup : List Instr :=
  [.mov .r9 (.mem (at_ .rbx 0)), .mov32 .rdi (.imm 256), .alu32 .sub .rdi (.reg .r12), .mov32 .r12 (.imm 136)]

/-- The loop's bytes: `count` of them at `scratch + off`. -/
def bArgs (off count : Nat) : List Instr :=
  [.mov .rsi (.reg .rbx), .alu .add .rsi (.imm (BitVec.ofNat 32 off)), .mov32 .rcx (.imm (BitVec.ofNat 32 count)),
    .mov32 .r11 (.imm 0)]

/-- The byte `j`. -/
def bLoad : List Instr := [.movzx8 .rax (at_ .rsi 0)]

/-- `c[i] ← c[j]`; and if `j ≤ i`, `c[j] ← ±1`, the sign bits shifted and `i` incremented, else `c[j] ← 0`. -/
def bPut : List Instr :=
  [.mov32 .rdx (.mem cJ), .store32 aJ .rdx, .mov .r10 (.reg .r9), .shift .shr .r10 1, .alu32 .sbb .rdx (.reg .rdx),
    .alu32 .and .rdx (.imm (qImm - 2)), .alu32 .add .rdx (.imm 1), .alu .cmp .rdi (.reg .rax),
    .cmov .b .rdx (.reg .r11), .cmov .ae .r9 (.reg .r10), .alu .sbb .rdi (.imm (-1)), .store32 cJ .rdx]

def bLoop : Prog isa := .loop (.seq (.block bLoad) (.seq (.block bPut) (.block (rbStepEnd 1)))) .ne

/-- `i` and the sign bits saved and restored. -/
def bSave : List Instr := [.store (at_ .rbx 2016) .rdi, .store (at_ .rbx 2008) .r9]
def bRestore : List Instr := [.mov .rdi (.mem (at_ .rbx 2016)), .mov .r9 (.mem (at_ .rbx 2008))]

/-- 136 more bytes of the output, and the loop over them. -/
def bMore : Prog isa :=
  .seq (.block bSave) (.seq (squeezeMore 136 976 136) (.seq (.block (bRestore ++ bArgs 976 136)) bLoop))

def sampleInBall : Prog isa :=
  .seq (.block (pro .r8 .rcx (.reg .rdx) (.reg .rsi)))
    (.seq (absorbed 136) (.seq bZero (.seq (.block (bSetup ++ bArgs 8 128)) (.seq bLoop
      (.seq (.block [.alu .cmp .rdi (.imm 256)]) (.seq (.ite .b bMore (.block [])) (.block (retJ ++ epi))))))))

end VG.Impl.MlDsa.X86_64.Sample
