module
public import Rind.Aarch64.VpaesBinding
@[expose] public section

/- These two families use the assembly execution model in their entry
predicates. Keep that dependency out of the VG interface in Abi. -/
open Aeneas Aeneas.Std VG
namespace rind.aarch64
open rind.aarch64.asm

section
open vpaes rind.aarch64.aes.low.aarch64.vpaes_armv8 Rind.AArch64.Vpaes

/-- A Rust object spans at most `isize::MAX` bytes, so a slice of blocks
spans fewer than 2^63 and leaves room for the key, tables and stack. -/
inductive VpaesLinked : {α : Type} → abi.Call I α → Prop where
  | set_encrypt (a : vale.Algorithm) (key : Slice U8) (hk : key.length = 4 * vale.nk a) :
      VpaesLinked (keyCall (set_encrypt_key_asm key ⟨keyBits a⟩ ⟨Std.Array.repeat 60#usize 0#u32, 0#u32⟩)
        encView false a key)
  | set_decrypt (a : vale.Algorithm) (key : Slice U8) (hk : key.length = 4 * vale.nk a) :
      VpaesLinked (keyCall (set_decrypt_key_asm key ⟨keyBits a⟩ ⟨Std.Array.repeat 60#usize 0#u32, 0#u32⟩)
        decView true a key)
  | encrypt {a kw k} (h : KeyIs a kw k) (b) :
      VpaesLinked (blockCall (encrypt_asm k b (Std.Array.repeat 16#usize 0#u8)) false a kw b)
  | decrypt {a kw k} (h : DecKeyIs a kw k) (b) :
      VpaesLinked (blockCall (decrypt_asm k b) true a kw b)
  | ctr {a kw k} (h : KeyIs a kw k) (iv) (blocks : Slice Block) (hn : 16 * blocks.length < 2 ^ 63) :
      VpaesLinked (modeCall (ctr32_asm k iv blocks) id .ctr a kw iv blocks)
  | cbc {a kw K} {key : K} {m} (h : CbcSchedule a kw key m) (iv) (blocks : Slice Block)
      (bytes : Usize) (len : bytes.val = 16 * blocks.length) (hn : bytes.val < 2 ^ 63) :
      VpaesLinked (modeCall (cbc_asm blocks bytes key iv (if m = .dec then 0#i32 else 1#i32)) Prod.fst
        m a kw iv blocks)

end

/-- The Rust wrapper skips an empty fold, and Rust bounds the blocks as for
`VpaesLinked`. -/
inductive GhashNeonLinked : {α : Type} → abi.Call I α → Prop where
  | init (h : Std.Array U64 2#usize) : GhashNeonLinked (ghashNeon.initCall h)
  | ghash (xi t) (bs : Slice vpaes.Block) (hne : 0 < bs.length) (hn : 16 * bs.length < 2 ^ 63) :
      GhashNeonLinked (ghashNeon.ghashCall xi t bs)

axiom aapcs64_call.ghashneon {α} {c : abi.Call I α} :
    GhashNeonLinked c → abi.Sound c
axiom aapcs64_call.vpaes {α} {c : abi.Call I α} :
    VpaesLinked c → abi.Sound c

end rind.aarch64
