module
public import Rind.AssemblyAxiom
public import Rind.Aarch64.VpaesBinding
public import RindIsa.Proven.AArch64.Vpaes
@[expose] public section

namespace rind.aarch64

open Aeneas Aeneas.Std VG
open rind.aarch64.asm

section
open vpaes rind.aarch64.aes.low.aarch64.vpaes_armv8 Rind.AArch64.Vpaes

/-- Each routine and its helpers run on Arm's Sail model from their loaded
words, for a link that reaches the helpers without a veneer. A Rust object
spans at most `isize::MAX` bytes, so a slice of blocks spans fewer than 2^63
and leaves room for the key, tables and stack: `vpaes.linked_entry` gives
every call here an entry state. -/
inductive VpaesLinked : {α : Type} → ArmPilot.Routine.CallsCall α → Prop where
  | set_encrypt (a : vale.Algorithm) (key : Slice U8) (hk : key.length = 4 * vale.nk a) :
      VpaesLinked (keyCall (set_encrypt_key_asm key ⟨keyBits a⟩ ⟨Std.Array.repeat 60#usize 0#u32, 0#u32⟩)
        encView false a key)
  | set_decrypt (a : vale.Algorithm) (key : Slice U8) (hk : key.length = 4 * vale.nk a) :
      VpaesLinked (keyCall (set_decrypt_key_asm key ⟨keyBits a⟩ ⟨Std.Array.repeat 60#usize 0#u32, 0#u32⟩)
        decView true a key)
  | encrypt {a kw k} (h : KeyHolds a kw k) (b) :
      VpaesLinked (blockCall (encrypt_asm k b (Std.Array.repeat 16#usize 0#u8)) false a kw b)
  | decrypt {a kw k} (h : DecKeyHolds a kw k) (b) :
      VpaesLinked (blockCall (decrypt_asm k b) true a kw b)
  | ctr {a kw k} (h : KeyHolds a kw k) (iv) (blocks : Slice Block) (hn : 16 * blocks.length < 2 ^ 63) :
      VpaesLinked (modeCall (ctr32_asm k iv blocks) id .ctr a kw iv blocks)
  | cbc {a kw K} {key : K} {m} (h : CbcSchedule a kw key m) (iv) (blocks : Slice Block)
      (bytes : Usize) (len : bytes.val = 16 * blocks.length) (hn : bytes.val < 2 ^ 63) :
      VpaesLinked (modeCall (cbc_asm blocks bytes key iv (if m = .dec then 0#i32 else 1#i32)) Prod.fst
        m a kw iv blocks)

end

-- Pin the programs used by these hand-written calls to the release inventory.
example : (registered_sail_program% "rind::low::aarch64::vpaes_armv8::vpaes_set_encrypt_key") =
    Rind.AArch64.Vpaes.setKey false := rfl
example : (registered_sail_program% "rind::low::aarch64::vpaes_armv8::vpaes_set_decrypt_key") =
    Rind.AArch64.Vpaes.setKey true := rfl
example : (registered_sail_program% "rind::low::aarch64::vpaes_armv8::vpaes_ctr32_encrypt_blocks") =
    Rind.AArch64.Vpaes.ctr := rfl
example : (registered_sail_program% "rind::low::aarch64::vpaes_armv8::vpaes_cbc_encrypt") =
    Rind.AArch64.Vpaes.cbc := rfl
example : (registered_sail_program% "rind::low::aarch64::vpaes_armv8::vpaes_encrypt") =
    Rind.AArch64.Vpaes.encrypt := rfl
example : (registered_sail_program% "rind::low::aarch64::vpaes_armv8::vpaes_decrypt") =
    Rind.AArch64.Vpaes.decrypt := rfl

axiom aapcs64_call.vpaes {α} {c : ArmPilot.Routine.CallsCall α} :
    VpaesLinked c → abi.Sound c

end rind.aarch64
