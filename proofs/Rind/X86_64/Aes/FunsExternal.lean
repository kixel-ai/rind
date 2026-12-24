module
public import Rind.X86_64.Funs
public import Rind.X86_64.Aes.AssemblyExternal
public import Rind.X86_64.AesGcmModel
public import Rind.X86_64.AesOps.Funs
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace rind.x86_64.aes

/-! Vale's AES-GCM routines, behind their Rust wrappers. -/

opaque low.x86_64.aes_gcm_avx.counter_block
  :
  Std.Array Std.U8 12#usize → Std.Array Std.U8 16#usize →
    Std.Array (Std.Array Std.U8 16#usize) 8#usize → low.x86_64.cpu.HaveAvxMovbeForAesGcm →
    Result (Std.Array Std.U8 16#usize)

opaque low.x86_64.aes_gcm_avx.aead
  (ENC : Bool) :
  low.x86_64.aes.HwKey → Std.Array (Std.Array Std.U8 16#usize) 8#usize →
    low.x86_64.aes_gcm_avx.Buffers → low.x86_64.cpu.HaveAvxMovbeForAesGcm →
    Result (Std.U64 × low.x86_64.aes_gcm_avx.Buffers)

/-- aws-lc's AES-NI CBC routine, encrypting; `Rind.X86_64.AesModesLow` restates
its HOL Light theorem. -/
opaque low.x86_64.aes_cbc.hw_encrypt
  : low.x86_64.aes.HwKey → Std.Array Std.U8 16#usize → Slice (Std.Array Std.U8 16#usize) →
    Result (Slice (Std.Array Std.U8 16#usize))

/-- aws-lc's AES-NI CBC routine, decrypting; `Rind.X86_64.AesModesLow` restates
its HOL Light theorem. -/
opaque low.x86_64.aes_cbc.hw_decrypt
  : low.x86_64.aes.HwDecKey → Std.Array Std.U8 16#usize → Slice (Std.Array Std.U8 16#usize) →
    Result (Slice (Std.Array Std.U8 16#usize))

/-! pyca/verified-garbage's three AES-GCM calls, whose contracts
`Generated/VgAesGcm.lean` states. Aeneas translates their callers. -/

opaque low.x86_64.aes_gcm_vg.prepare : Std.Array U64 129#usize → Result (Std.Array U64 129#usize)

opaque low.x86_64.aes_gcm_vg.seal_call
  : Std.Array U64 129#usize → Usize → Std.Array U8 12#usize → Slice U8 → Slice U8 →
    Std.Array U8 16#usize → Result ((Slice U8) × (Std.Array U8 16#usize))

opaque low.x86_64.aes_gcm_vg.open_call
  : Std.Array U64 129#usize → Usize → Std.Array U8 12#usize → Slice U8 → Slice U8 →
    Std.Array U8 16#usize → Result (U32 × (Slice U8))

opaque low.x86_64.cpu.HaveAesHardware.check : Result (Option low.x86_64.cpu.HaveAesHardware)

opaque low.x86_64.cpu.HaveAvxMovbeForAesGcm.check
  : Result (Option low.x86_64.cpu.HaveAvxMovbeForAesGcm)

opaque low.x86_64.cpu.HaveAvxMovbeForAesGcm.Insts.CoreCloneClone.clone
  : low.x86_64.cpu.HaveAvxMovbeForAesGcm → Result low.x86_64.cpu.HaveAvxMovbeForAesGcm

opaque low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check
  : Result (Option low.x86_64.cpu.HaveVaesAvx2ForAesGcm)

opaque low.x86_64.cpu.HaveAvx512ForAesGcm.check
  : Result (Option low.x86_64.cpu.HaveAvx512ForAesGcm)

opaque low.x86_64.cpu.HaveAvx512ForAesGcm.is_zen5
  : low.x86_64.cpu.HaveAvx512ForAesGcm → Result Bool

opaque low.x86_64.cpu.HaveAvx512ForAesGcm.vg_anywhere
  : low.x86_64.cpu.HaveAvx512ForAesGcm → Result low.x86_64.cpu.HaveAvx512ForVgAesGcm

opaque low.x86_64.cpu.HaveAvx512ForAesGcm.Insts.CoreCloneClone.clone
  : low.x86_64.cpu.HaveAvx512ForAesGcm → Result low.x86_64.cpu.HaveAvx512ForAesGcm

/-- Vale's token from the VAES tier's, which reads nothing.
`admin/prove` fails unless this quote is still its body:

```rust
    pub(crate) fn avx_movbe(self) -> HaveAvxMovbeForAesGcm {
        HaveAvxMovbeForAesGcm(())
    }

```
-/
def low.x86_64.cpu.HaveVaesAvx2ForAesGcm.avx_movbe (_ : low.x86_64.cpu.HaveVaesAvx2ForAesGcm) :
    Result low.x86_64.cpu.HaveAvxMovbeForAesGcm := ok ⟨⟩

end rind.x86_64.aes
