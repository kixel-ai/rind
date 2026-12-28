module
public import Rind.X86_64.Registry
public import Rind.X86_64.AsmLayout
public import Rind.X86_64.VpaesBinding
public import RindIsa.Proven.X86_64.Vpaes
@[expose] public section

namespace rind.x86_64

open Aeneas Aeneas.Std VG
open rind.x86_64.asm

open vpaes Rind.X86_64.Vpaes
open rind.x86_64.low.x86_64.vpaes_x86_64

inductive VpaesLinked : {α : Type} → abi.Call I α → Prop where
  | set_encrypt (a : vale.Algorithm) (key : Slice U8) (hk : key.length = 4 * vale.nk a) :
      VpaesLinked (keyCall (set_encrypt_key_asm key ⟨bits a⟩ ⟨Std.Array.repeat 60#usize 0#u32, 0#u32⟩)
        forward setEncryptKey a key)
  | set_decrypt (a : vale.Algorithm) (key : Slice U8) (hk : key.length = 4 * vale.nk a) :
      VpaesLinked (keyCall (set_decrypt_key_asm key ⟨bits a⟩ ⟨Std.Array.repeat 60#usize 0#u32, 0#u32⟩)
        inverse setDecryptKey a key)
  | encrypt {a kw k} (h : KeyIs a kw k) (b) :
      VpaesLinked (blockCall (encrypt_asm k b (Std.Array.repeat 16#usize 0#u8)) encrypt a kw false b)
  | decrypt {a kw k} (h : DecKeyIs a kw k) (b) :
      VpaesLinked (blockCall (decrypt_asm k b) decrypt a kw true b)
  | ctr {a kw k} (h : KeyIs a kw k) (iv) (blocks : Slice Block) (hn : 16 * blocks.length < 2 ^ 63) :
      VpaesLinked (modeCall (ctr32_asm k iv blocks) id ctr32EncryptBlocks a kw iv blocks none)
  | cbc {a kw K} {key : K} {dec} (h : CbcSchedule a kw key dec) (iv) (blocks : Slice Block)
      (bytes : Usize) (len : bytes.val = 16 * blocks.length) (hn : bytes.val < 2 ^ 63) :
      VpaesLinked (modeCall (cbc_asm blocks bytes key iv (if dec then 0#i32 else 1#i32)) Prod.fst
        Rind.X86_64.Vpaes.cbcEncrypt a kw iv blocks (some dec))

-- Pin the programs used by these hand-written calls to the release inventory.
example : (registered_program% "rind::low::x86_64::vpaes_x86_64::vpaes_cbc_encrypt") =
    Rind.X86_64.Vpaes.cbcEncrypt := rfl
example : (registered_program% "rind::low::x86_64::vpaes_x86_64::vpaes_ctr32_encrypt_blocks") =
    Rind.X86_64.Vpaes.ctr32EncryptBlocks := rfl
example : (registered_program% "rind::low::x86_64::vpaes_x86_64::vpaes_decrypt") =
    Rind.X86_64.Vpaes.decrypt := rfl
example : (registered_program% "rind::low::x86_64::vpaes_x86_64::vpaes_encrypt") =
    Rind.X86_64.Vpaes.encrypt := rfl
example : (registered_program% "rind::low::x86_64::vpaes_x86_64::vpaes_set_decrypt_key") =
    Rind.X86_64.Vpaes.setDecryptKey := rfl
example : (registered_program% "rind::low::x86_64::vpaes_x86_64::vpaes_set_encrypt_key") =
    Rind.X86_64.Vpaes.setEncryptKey := rfl

axiom sysv_x86_64_call.vpaes {α} {c : abi.Call I α} :
    VpaesLinked c → abi.Sound c

end rind.x86_64
