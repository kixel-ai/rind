module

public import VerifiedGarbage.Impl.MlKem.X86_64.Sample

/-!
# ML-DSA on x86-64: sampling from SHAKE

The sampling functions `vg_mldsa_rej_ntt_poly`, `vg_mldsa_rej_bounded_poly`,
`vg_mldsa_expand_mask_poly` and `vg_mldsa_sample_in_ball` share a layout and
a prologue. Each keeps its working space `scratch` (2048 bytes) in `rbx`, its
output polynomial in `rbp`. `r12` holds the sampler parameter (`eta`,
`gamma1` or `tau`) where needed, or the SHAKE position in streaming samplers.
The caller's values are saved in `scratch[2024..2048)` (`save`) and
restored at the end (`epi`); subcalls preserve the layout registers. `scratch`
holds, from byte 0, the Keccak state (200 bytes), the working space of the
sponge functions (640 bytes) and, from byte 840, the XOF output.

`sponge rate outlen` hashes the message at `rcx` of `r8` bytes: it zeroes the
state (the empty message), absorbs the message with `vg_keccak_absorb`, pads
it with `vg_keccak_pad` (SHAKE's suffix `0x1f`) from the position absorbing
returns (`absorbed rate`), and squeezes `outlen` bytes to `scratch + 840` with
`vg_keccak_squeeze`. Its returned position permits subsequent output to
continue within the same block. Its addresses and branches depend only on
the pointers and the length.
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86_64.Sample

open VG.X86_64
open VG.Impl.MlKem.X86_64 (at_)

/-- `q = 8380417`, as an immediate. -/
def qImm : BitVec 32 := 8380417

/-- Save `rbx`, `rbp` and `r12` at `scr + 2024`, and set up the layout: `rbx`
= `scr`, `rbp` = `a`, `r12` = the parameter, `rcx` = the message (from `rdi`)
and `r8` = its length. -/
def pro (scr a : Reg) (prm len : Src) : List Instr :=
  [.store (at_ scr 2024) .rbx, .store (at_ scr 2032) .rbp, .store (at_ scr 2040) .r12, .mov .rbx (.reg scr),
    .mov .rbp (.reg a), .mov32 .r12 prm, .mov .rcx (.reg .rdi), .mov .r8 len]

/-- The 25 lanes of the state at `rbx`, zeroed (as `vg_mlkem_sample_ntt` does). -/
def zeroSt : List Instr := ([.alu32 .xor .rax (.reg .rax)] : List Instr) ++ Impl.MlKem.X86_64.zeroSt .rbx 0

/-- The arguments of `absorb` but the message (`rcx`, `r8`). -/
def absArgs (rate : BitVec 32) : List Instr :=
  [.mov .rdi (.reg .rbx), .mov32 .rsi (.imm rate), .alu32 .xor .rdx (.reg .rdx), .mov .r9 (.reg .rbx),
    .alu .add .r9 (.imm 200)]

/-- The arguments of `pad`, from the position `absorb` returned. -/
def padArgs (rate : BitVec 32) : List Instr :=
  [.mov .rdi (.reg .rbx), .mov32 .rsi (.imm rate), .mov .rdx (.reg .rax), .mov32 .rcx (.imm 0x1f),
    .mov .r8 (.reg .rbx), .alu .add .r8 (.imm 200)]

/-- The arguments of `squeeze`. -/
def sqzArgs (rate outlen : BitVec 32) : List Instr :=
  [.mov .rdi (.reg .rbx), .mov32 .rsi (.imm rate), .alu32 .xor .rdx (.reg .rdx), .mov .rcx (.reg .rbx),
    .alu .add .rcx (.imm 840), .mov32 .r8 (.imm outlen), .mov .r9 (.reg .rbx), .alu .add .r9 (.imm 200)]

/-- The state at `rbx` that has absorbed the message at `rcx`, of `r8` bytes,
and its padding: its first `rate` bytes are the first of the output. -/
def absorbed (rate : BitVec 32) : Prog isa :=
  .seq (.block (zeroSt ++ absArgs rate))
    (.seq (.call "vg_keccak_absorb_scratch" Impl.Sha3.X86_64.Stream.absorb)
      (.seq (.block (padArgs rate)) (.call "vg_keccak_pad_scratch" Impl.Sha3.X86_64.Stream.pad)))

/-- `outlen` bytes of SHAKE with the rate `rate` of the message at `rcx`, of
`r8` bytes, to `rbx + 840`. -/
def sponge (rate outlen : BitVec 32) : Prog isa :=
  .seq (absorbed rate) (.seq (.block (sqzArgs rate outlen))
    (.call "vg_keccak_squeeze_scratch" Impl.Sha3.X86_64.Stream.squeeze))

/-- Retain the squeeze position in the sampler parameter register. -/
def savePosition : List Instr := [.mov .r12 (.reg .rax)]

/-- Initial SHAKE output, retaining the state and the returned position. -/
def spongeStream (rate outlen : BitVec 32) : Prog isa :=
  .seq (sponge rate outlen) (.block savePosition)

/-- Append output from the existing state and position, without absorbing or
padding again. `offset` is the destination offset within scratch. -/
def moreArgs (rate offset outlen : BitVec 32) : List Instr :=
  [.mov .rdi (.reg .rbx), .mov32 .rsi (.imm rate), .mov .rdx (.reg .r12),
    .mov .rcx (.reg .rbx), .alu .add .rcx (.imm offset), .mov32 .r8 (.imm outlen),
    .mov .r9 (.reg .rbx), .alu .add .r9 (.imm 200)]

def squeezeMore (rate offset outlen : BitVec 32) : Prog isa :=
  .seq (.block (moreArgs rate offset outlen))
    (.call "vg_keccak_squeeze_scratch" Impl.Sha3.X86_64.Stream.squeeze)

/-- Save the accepted coefficient count across a squeeze. -/
def saveCount : List Instr := [.store (at_ .rbx 2016) .rdi]

/-- Resume parsing with the previous coefficient count. -/
def resumeArgs (offset count : BitVec 32) : List Instr :=
  [.mov .rdi (.mem (at_ .rbx 2016)), .mov .rsi (.reg .rbx),
    .alu .add .rsi (.imm offset), .mov32 .rcx (.imm count)]

/-- `rbp`, `r12` and `rbx` restored. -/
def epi : List Instr :=
  [.mov .rbp (.mem (at_ .rbx 2032)), .mov .r12 (.mem (at_ .rbx 2040)), .mov .rbx (.mem (at_ .rbx 2024))]

/-- `rax ← rdi >> 8`: 1 if `rdi` = 256, 0 if it is less. -/
def retJ : List Instr := [.mov .rax (.reg .rdi), .shift .shr .rax 8]

/-- `a[rdi]`: `[rbp + 4 rdi]`. -/
def aJ : MemOp := { base := .rbp, index := some .rdi, scale := 4 }

end VG.Impl.MlDsa.X86_64.Sample
