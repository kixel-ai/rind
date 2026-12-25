module
import all ArmPilot.Bignum
import all ArmPilot.Carry
import all ArmPilot.Copy
import all ArmPilot.CopyWords
import all ArmPilot.Data
import all ArmPilot.DataWords
import all ArmPilot.Encode
import all ArmPilot.Frame
import all ArmPilot.ImmediateWords
import all ArmPilot.Lanes
import all ArmPilot.Link
import all ArmPilot.Mix
import all ArmPilot.PairWords
import all ArmPilot.Permute
import all ArmPilot.Sha
import all ArmPilot.Shift
import all ArmPilot.Simd
import all ArmPilot.Tables
import all ArmPilot.TransferWords
import all ArmPilot.Vector
import all ArmPilot.VectorWords
import Rind.Aarch64.Aapcs64Proof
import all Rind.Aarch64.Abi
import all Rind.Aarch64.AesBlock
import all Rind.Aarch64.AesCbc
import all Rind.Aarch64.AesCtr8
import all Rind.Aarch64.AesSail
import Rind.Aarch64.Boundary

theorem rind.aarch64.aes_possible {α} {c : ArmPilot.Routine.SailCall α} :
    rind.aarch64.AesLinked c → rind.abi.Possible c := by
  rintro ⟨⟩ <;> exact (rind.aarch64.aapcs64.sail_possible _).imp_right fun h s u _ _ => h s u

-- The entries leave the keys, blocks and CTR's counter to differ.
namespace rind.aarch64
open VG
namespace aesBlock
open ArmPilot.Routine Rind.AArch64.AesBlock
local macro "timed " thm:ident code:term:max pre:term:max rs:term:max sail:term:max : command =>
  `(theorem $thm : SailCT $code (fun s => ∃ x, $pre x s) (pointers $rs) := timing $code $rs $sail)
timed encrypt128 (prog false 10) (BlockPre false 10) [.x0, .x1, .x2] (block_sail false (by simp))
timed encrypt192 (prog false 12) (BlockPre false 12) [.x0, .x1, .x2] (block_sail false (by simp))
timed encrypt256 (prog false 14) (BlockPre false 14) [.x0, .x1, .x2] (block_sail false (by simp))
timed decrypt128 (prog true 10) (BlockPre true 10) [.x0, .x1] (block_sail true (by simp))
timed decrypt192 (prog true 12) (BlockPre true 12) [.x0, .x1] (block_sail true (by simp))
timed decrypt256 (prog true 14) (BlockPre true 14) [.x0, .x1] (block_sail true (by simp))
timed expand128 (schedule128 false) (ExpandPre .AES_128) [.x0, .x1] (expand_sail false .AES_128)
timed expandInverse128 (schedule128 true) (ExpandPre .AES_128) [.x0, .x1] (expand_sail true .AES_128)
timed expand192 (schedule192 false) (ExpandPre .AES_192) [.x0, .x1] (expand_sail false .AES_192)
timed expandInverse192 (schedule192 true) (ExpandPre .AES_192) [.x0, .x1] (expand_sail true .AES_192)
timed expand256 (schedule256 false) (ExpandPre .AES_256) [.x0, .x1] (expand_sail false .AES_256)
timed expandInverse256 (schedule256 true) (ExpandPre .AES_256) [.x0, .x1] (expand_sail true .AES_256)
timed ctr128 (ctr8 10) (Ctr8Entry 10) [.x0, .x1, .x2, .x3] (ctr8_sail (by simp))
timed ctr192 (ctr8 12) (Ctr8Entry 12) [.x0, .x1, .x2, .x3] (ctr8_sail (by simp))
timed ctr256 (ctr8 14) (Ctr8Entry 14) [.x0, .x1, .x2, .x3] (ctr8_sail (by simp))
timed cbcEnc128 (cbcEnc 10) (CbcEntry 10) [.x0, .x1, .x2, .x3] (cbc_sail false (by simp))
timed cbcEnc192 (cbcEnc 12) (CbcEntry 12) [.x0, .x1, .x2, .x3] (cbc_sail false (by simp))
timed cbcEnc256 (cbcEnc 14) (CbcEntry 14) [.x0, .x1, .x2, .x3] (cbc_sail false (by simp))
timed cbcDec128 (cbcDec 10) (CbcEntry 10) [.x0, .x1, .x2, .x3] (cbc_sail true (by simp))
timed cbcDec192 (cbcDec 12) (CbcEntry 12) [.x0, .x1, .x2, .x3] (cbc_sail true (by simp))
timed cbcDec256 (cbcDec 14) (CbcEntry 14) [.x0, .x1, .x2, .x3] (cbc_sail true (by simp))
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
