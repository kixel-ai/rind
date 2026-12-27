module
import Rind.Aarch64.Aapcs64Possible
import all Rind.Aarch64.Abi.Aes
import all Rind.Aarch64.AesBlock
import all Rind.Aarch64.AesCbc
import all Rind.Aarch64.AesCtr8
import all Rind.Aarch64.AesSail
import Rind.Aarch64.Boundary

theorem rind.aarch64.aes_possible {α} {c : rind.aarch64.aapcs64.Call α} (h : rind.aarch64.AesLinked c) :
    rind.abi.Possible c := by cases h <;> exact rind.aarch64.aapcs64.CallDesc.possible _

namespace rind.aarch64
open VG aapcs64
-- The AES calls' entries leave the keys, blocks and CTR's counter to differ.
namespace aesBlock
open Rind.AArch64.AesBlock
local macro "timed " thm:ident code:ident pre:term:max rs:term:max sail:term:max : command =>
  `(theorem $thm : ($code).ConstantTime (Described fun s => ∃ x, $pre x s) (Public $rs) :=
    masked_constant_time $rs $sail)
timed encrypt128 release.aes.aes128_block_asm (BlockPre false 10) [0, 1, 2] (block_sail false (by simp))
timed encrypt192 release.aes.aes192_block_asm (BlockPre false 12) [0, 1, 2] (block_sail false (by simp))
timed encrypt256 release.aes.aes256_block_asm (BlockPre false 14) [0, 1, 2] (block_sail false (by simp))
timed decrypt128 release.aes.aes128_block_dec_asm (BlockPre true 10) [0, 1] (block_sail true (by simp))
timed decrypt192 release.aes.aes192_block_dec_asm (BlockPre true 12) [0, 1] (block_sail true (by simp))
timed decrypt256 release.aes.aes256_block_dec_asm (BlockPre true 14) [0, 1] (block_sail true (by simp))
timed expandInverse128 release.aes.aes128_expand_inverse_asm (ExpandPre .AES_128) [0, 1] (expand_sail true .AES_128)
timed expandInverse192 release.aes.aes192_expand_inverse_asm (ExpandPre .AES_192) [0, 1] (expand_sail true .AES_192)
timed expandInverse256 release.aes.aes256_expand_inverse_asm (ExpandPre .AES_256) [0, 1] (expand_sail true .AES_256)
timed expand128 release.aes.aes128_expand_asm (ExpandPre .AES_128) [0, 1] (expand_sail false .AES_128)
timed expand192 release.aes.aes192_expand_asm (ExpandPre .AES_192) [0, 1] (expand_sail false .AES_192)
timed expand256 release.aes.aes256_expand_asm (ExpandPre .AES_256) [0, 1] (expand_sail false .AES_256)
timed ctr128 release.aes_ctr.aes128_ctr8_asm (Ctr8Entry 10) [0, 1, 2, 3] (ctr8_sail (by simp))
timed ctr192 release.aes_ctr.aes192_ctr8_asm (Ctr8Entry 12) [0, 1, 2, 3] (ctr8_sail (by simp))
timed ctr256 release.aes_ctr.aes256_ctr8_asm (Ctr8Entry 14) [0, 1, 2, 3] (ctr8_sail (by simp))
timed cbcEnc128 release.aes_cbc.aes128_cbc_encrypt_asm (CbcEntry 10) [0, 1, 2, 3] (cbc_sail false (by simp))
timed cbcEnc192 release.aes_cbc.aes192_cbc_encrypt_asm (CbcEntry 12) [0, 1, 2, 3] (cbc_sail false (by simp))
timed cbcEnc256 release.aes_cbc.aes256_cbc_encrypt_asm (CbcEntry 14) [0, 1, 2, 3] (cbc_sail false (by simp))
timed cbcDec128 release.aes_cbc.aes128_cbc_decrypt_asm (CbcEntry 10) [0, 1, 2, 3] (cbc_sail true (by simp))
timed cbcDec192 release.aes_cbc.aes192_cbc_decrypt_asm (CbcEntry 12) [0, 1, 2, 3] (cbc_sail true (by simp))
timed cbcDec256 release.aes_cbc.aes256_cbc_decrypt_asm (CbcEntry 14) [0, 1, 2, 3] (cbc_sail true (by simp))
end aesBlock
end rind.aarch64

#check_spec_boundary rind.aarch64.aapcs64_call.aes using rind.aarch64.aes_possible
  timed [rind.aarch64.aesBlock.encrypt128, rind.aarch64.aesBlock.encrypt192, rind.aarch64.aesBlock.encrypt256,
    rind.aarch64.aesBlock.decrypt128, rind.aarch64.aesBlock.decrypt192, rind.aarch64.aesBlock.decrypt256,
    rind.aarch64.aesBlock.expand128, rind.aarch64.aesBlock.expandInverse128, rind.aarch64.aesBlock.expand192,
    rind.aarch64.aesBlock.expandInverse192, rind.aarch64.aesBlock.expand256, rind.aarch64.aesBlock.expandInverse256,
    rind.aarch64.aesBlock.ctr128, rind.aarch64.aesBlock.ctr192, rind.aarch64.aesBlock.ctr256,
    rind.aarch64.aesBlock.cbcEnc128, rind.aarch64.aesBlock.cbcEnc192, rind.aarch64.aesBlock.cbcEnc256,
    rind.aarch64.aesBlock.cbcDec128, rind.aarch64.aesBlock.cbcDec192, rind.aarch64.aesBlock.cbcDec256]
#check_spec_boundary rind.aarch64.aesBlock.correct
#check_spec_boundary rind.aarch64.aesBlock.constant_time
#check_spec_boundary rind.aarch64.aesBlock.expand_correct
#check_spec_boundary rind.aarch64.aesBlock.expand_constant_time
#check_spec_boundary rind.aarch64.aesBlock.expand192_correct
#check_spec_boundary rind.aarch64.aesBlock.expand192_constant_time
#check_spec_boundary rind.aarch64.aesBlock.expand256_correct
#check_spec_boundary rind.aarch64.aesBlock.expand256_constant_time
#check_spec_boundary rind.aarch64.aesBlock.ctr8_correct
#check_spec_boundary rind.aarch64.aesBlock.ctr8_constant_time
#check_spec_boundary rind.aarch64.aesBlock.cbcEnc_correct
#check_spec_boundary rind.aarch64.aesBlock.cbcEnc_constant_time
#check_spec_boundary rind.aarch64.aesBlock.cbcDec_correct
#check_spec_boundary rind.aarch64.aesBlock.cbcDec_constant_time
#check_spec_boundary rind.aarch64.aesBlock.block_sail
#check_spec_boundary rind.aarch64.aesBlock.expand_sail
#check_spec_boundary rind.aarch64.aesBlock.ctr8_sail
#check_spec_boundary rind.aarch64.aesBlock.cbc_sail
