module
public import Rind.Armv7.Funs
public import Rind.Armv7.Aes.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace rind.armv7.aes

/-! aws-lc's AES and GHASH assembly for the crypto extension, whose HOL Light
proofs `Rind.Armv7.AesHw` and `Rind.Armv7.GhashV8` restate, and its AES for
NEON, whose HOL Light proofs `Rind.Armv7.AesNeon` restates; `NeonKey::new`
and `NeonDecKey::new`, which each run a vpaes key setup and its conversion
for bsaes, are translated. So are `NeonKey::ctr32` and `NeonDecKey::cbc_decrypt`,
which split the blocks between bsaes and vpaes, and `NeonKey::cbc_encrypt`,
which chains `encrypt_block`. -/

opaque low.arm.aesv8_armx.AesHwKey.Insts.CoreCloneClone.clone
  : low.arm.aesv8_armx.AesHwKey → Result low.arm.aesv8_armx.AesHwKey

opaque low.arm.aesv8_armx.AesHwKey.new
  : Slice Std.U8 → low.arm.cpu.HaveCryptoExt → Result low.arm.aesv8_armx.AesHwKey

opaque low.arm.aesv8_armx.AesHwKey.encrypt_block
  : low.arm.aesv8_armx.AesHwKey → Array Std.U8 16#usize → Result (Array Std.U8 16#usize)

opaque low.arm.aesv8_armx.AesHwKey.ctr32
  : low.arm.aesv8_armx.AesHwKey → Array Std.U8 16#usize → Slice (Array Std.U8 16#usize) →
    Result (Slice (Array Std.U8 16#usize))

opaque low.arm.aesv8_armx.AesHwKey.cbc_encrypt
  : low.arm.aesv8_armx.AesHwKey → Array Std.U8 16#usize → Slice (Array Std.U8 16#usize) →
    Result (Slice (Array Std.U8 16#usize))

opaque low.arm.aesv8_armx.AesHwDecKey.new
  : Slice Std.U8 → low.arm.cpu.HaveCryptoExt → Result low.arm.aesv8_armx.AesHwDecKey

opaque low.arm.aesv8_armx.AesHwDecKey.decrypt_block
  : low.arm.aesv8_armx.AesHwDecKey → Array Std.U8 16#usize → Result (Array Std.U8 16#usize)

opaque low.arm.aesv8_armx.AesHwDecKey.cbc_decrypt
  : low.arm.aesv8_armx.AesHwDecKey → Array Std.U8 16#usize → Slice (Array Std.U8 16#usize) →
    Result (Slice (Array Std.U8 16#usize))

opaque low.arm.ghashv8_armx.GhashTable.Insts.CoreCloneClone.clone
  : low.arm.ghashv8_armx.GhashTable → Result low.arm.ghashv8_armx.GhashTable

opaque low.arm.ghashv8_armx.GhashTable.new
  : Array Std.U8 16#usize → low.arm.cpu.HaveCryptoExt → Result low.arm.ghashv8_armx.GhashTable

opaque low.arm.ghashv8_armx.GhashTable.ghash
  : low.arm.ghashv8_armx.GhashTable → Array Std.U8 16#usize → Slice (Array Std.U8 16#usize) →
    Result (Array Std.U8 16#usize)

opaque low.arm.vpaes_armv7.NeonKey.Insts.CoreCloneClone.clone
  : low.arm.vpaes_armv7.NeonKey → Result low.arm.vpaes_armv7.NeonKey

opaque low.arm.vpaes_armv7.Schedule.vpaes
  : Slice Std.U8 → low.arm.cpu.HaveNeon → Result low.arm.vpaes_armv7.Schedule

opaque low.arm.vpaes_armv7.Schedule.to_bsaes
  : low.arm.vpaes_armv7.Schedule → low.arm.cpu.HaveNeon → Result low.arm.vpaes_armv7.Schedule

opaque low.arm.vpaes_armv7.NeonKey.encrypt_block
  : low.arm.vpaes_armv7.NeonKey → Array Std.U8 16#usize → Result (Array Std.U8 16#usize)

opaque low.arm.vpaes_armv7.NeonKey.ctr32_bsaes
  : low.arm.vpaes_armv7.NeonKey → Array Std.U8 16#usize → Slice (Array Std.U8 16#usize) →
    Result (Slice (Array Std.U8 16#usize))

opaque low.arm.vpaes_armv7.NeonKey.ctr32_vpaes
  : low.arm.vpaes_armv7.NeonKey → Array Std.U8 16#usize → Slice (Array Std.U8 16#usize) →
    Result (Slice (Array Std.U8 16#usize))

opaque low.arm.vpaes_armv7.Schedule.vpaes_dec
  : Slice Std.U8 → low.arm.cpu.HaveNeon → Result low.arm.vpaes_armv7.Schedule

opaque low.arm.vpaes_armv7.Schedule.to_bsaes_dec
  : low.arm.vpaes_armv7.Schedule → low.arm.cpu.HaveNeon → Result low.arm.vpaes_armv7.Schedule

opaque low.arm.vpaes_armv7.NeonDecKey.decrypt_block
  : low.arm.vpaes_armv7.NeonDecKey → Array Std.U8 16#usize → Result (Array Std.U8 16#usize)

opaque low.arm.vpaes_armv7.NeonDecKey.cbc_decrypt_bsaes
  : low.arm.vpaes_armv7.NeonDecKey → Array Std.U8 16#usize → Slice (Array Std.U8 16#usize) →
    Result (Array Std.U8 16#usize × Slice (Array Std.U8 16#usize))

/-! The modes of the portable tier reached by the backend dispatch. -/

opaque low.portable.aes.AesDecKey.decrypt_block
  : low.portable.aes.AesDecKey → Array Std.U8 16#usize → Result (Array Std.U8 16#usize)

opaque low.portable.aes_ctr.apply
  : low.portable.aes.AesKey → Array Std.U8 12#usize → U32 → Slice U8 → Result (Slice U8)

opaque low.portable.aes_cbc.encrypt
  : low.portable.aes.AesKey → Array Std.U8 16#usize → Slice (Array Std.U8 16#usize) →
    Result (Slice (Array Std.U8 16#usize))

opaque low.portable.aes_cbc.decrypt
  : low.portable.aes.AesDecKey → Array Std.U8 16#usize → Slice (Array Std.U8 16#usize) →
    Result (Slice (Array Std.U8 16#usize))

/-! aws-lc's GHASH for NEON, whose HOL Light proofs `Rind.Armv7.GhashNeon`
restates. -/

opaque low.arm.ghash_armv4.NeonTable.Insts.CoreCloneClone.clone
  : low.arm.ghash_armv4.NeonTable → Result low.arm.ghash_armv4.NeonTable

opaque low.arm.ghash_armv4.NeonTable.new
  : Array Std.U8 16#usize → low.arm.cpu.HaveNeon → Result low.arm.ghash_armv4.NeonTable

opaque low.arm.ghash_armv4.NeonTable.ghash
  : low.arm.ghash_armv4.NeonTable → Array Std.U8 16#usize → Slice (Array Std.U8 16#usize) →
    Result (Array Std.U8 16#usize)

end rind.armv7.aes
