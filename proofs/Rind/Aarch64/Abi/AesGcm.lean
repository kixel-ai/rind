module
public import Rind.AssemblyAxiom
public import Rind.Aarch64.AesGcm192Binding
public import RindIsa.Proven.AArch64.AesGcm
@[expose] public section

namespace rind.aarch64

open Aeneas Aeneas.Std VG
open rind.aarch64.asm

/-- Both kernels run on Arm's Sail model from their loaded words. The caller
bounds the blocks below 2^61 bytes, which leaves room for the other borrows
and the frame: `gcm8x192.linked_entry` gives every call here an entry state. -/
inductive AesGcmLinked : {α : Type} → ArmPilot.Routine.SailCall α → Prop where
  | gcm192 (enc) (blocks : Slice (Std.Array U8 16#usize)) (tag ivec keys table)
      (h0 : 0 < blocks.length) (hn : blocks.length < 2 ^ 57) :
      AesGcmLinked (gcm8x192.invocation enc blocks tag ivec keys table)

-- Pin the programs used by these hand-written calls to the release inventory.
example : (registered_sail_program% "rind::low::aarch64::aes_gcm::aesv8_gcm_8x_enc_192") =
    gcm8x192.kernelProg true := rfl
example : (registered_sail_program% "rind::low::aarch64::aes_gcm::aesv8_gcm_8x_dec_192") =
    gcm8x192.kernelProg false := rfl

axiom aapcs64_call.aesgcm {α} {c : ArmPilot.Routine.SailCall α} :
    AesGcmLinked c → abi.Sound c

end rind.aarch64
