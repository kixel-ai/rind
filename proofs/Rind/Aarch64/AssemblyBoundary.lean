module
-- `#check_spec_boundary` reads the Sail lift's `bv_decide` certificates in these modules.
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
import Rind.Aarch64.Aapcs64Possible
import Rind.Aarch64.Aapcs64ResultProof
import Rind.Aarch64.CallBoundary
import all Rind.Aarch64.Abi
import all Rind.Aarch64.AesBlock
import all Rind.Aarch64.AesCbc
import all Rind.Aarch64.AesCtr8
import Rind.Aarch64.AesGcm192
import all Rind.Aarch64.AesGcm8x192Asm
import all Rind.Aarch64.AesGcm8x192Kernel
import all Rind.Aarch64.AesGcm8x192Sail
import Rind.Aarch64.AesGcmShort
import all Rind.Aarch64.AesGcmShortSail
import all Rind.Aarch64.AesSail
import all Rind.Aarch64.Argon2Sail
import all Rind.Aarch64.BignumCmpLtCt
import all Rind.Aarch64.BignumEqCt
import all Rind.Aarch64.BignumModAddCt
import all Rind.Aarch64.BignumModSubCt
import all Rind.Aarch64.BignumMuxCt
import all Rind.Aarch64.BnMul4xMont
import all Rind.Aarch64.BnMulMont
import all Rind.Aarch64.BnMulMontJoin
import all Rind.Aarch64.ChaCha20Poly1305Asm
import all Rind.Aarch64.ChaCha20Poly1305Open
import all Rind.Aarch64.ChaCha20Poly1305Sail
import all Rind.Aarch64.ChaCha20Poly1305Seal
import all Rind.Aarch64.CompareSail
import all Rind.Aarch64.GhashNeon
import all Rind.Aarch64.GhashNeonCt
import all Rind.Aarch64.GhashNeonInit
import all Rind.Aarch64.GhashNeonSail
import Rind.Aarch64.GhashPmull
import all Rind.Aarch64.GhashPmullAsm
import all Rind.Aarch64.GhashPmullSail
import Rind.Aarch64.MixAddBridge
import all Rind.Aarch64.MixSail
import all Rind.Aarch64.MlDsaAccSail
import all Rind.Aarch64.PointSelectSail
import Rind.Aarch64.RsaMontBridge
import Rind.Aarch64.Sha256Hw
import Rind.Aarch64.Sha256x4
import all Rind.Aarch64.Sha256HwAsm
import all Rind.Aarch64.Sha256ScalarAsm
import all Rind.Aarch64.Sha256Sail
import all Rind.Aarch64.Sha1NohwRoutine
import all Rind.Aarch64.Sha1HwRoutine
import all Rind.Aarch64.Sha1Sail
import all Rind.Aarch64.VgWitness
import all Rind.Aarch64.VpaesBlock
import all Rind.Aarch64.VpaesCt
import all Rind.Aarch64.VpaesModes
import all Rind.Aarch64.VpaesSetKey
import all Rind.Aarch64.VpaesBinding
import all Rind.Aarch64.VpaesCallsSail
import all Rind.Aarch64.VpaesWitness

-- Each calling rule names the theorem that its calls are possible, or has a
-- line in `Rind.CallBoundary`'s `exemptions`.
theorem rind.aarch64.vpaes.possible {α} {c : ArmPilot.Routine.CallsCall α} (h : rind.aarch64.VpaesLinked c) :
    rind.abi.Possible c := by
  refine ⟨(linked_entry h).imp fun s entry => ⟨entry, ?_⟩, fun s u _ _ => linked_output h s u⟩
  cases h <;> exact ⟨entry.1, entry.2.1, entry.2.2.1⟩
theorem rind.aarch64.mixadd_possible {α} {c : rind.aarch64.aapcs64.Call α} (h : rind.aarch64.MixAddLinked c) :
    rind.abi.Possible c := by cases h <;> exact rind.aarch64.aapcs64.CallDesc.possible _
theorem rind.aarch64.compare_possible {α} {c : rind.aarch64.aapcs64.Call α} (h : rind.aarch64.CompareLinked c) :
    rind.abi.Possible c := by cases h <;> exact rind.aarch64.aapcs64.CallDesc.possible_usize
theorem rind.aarch64.rsamont_possible {α} {c : rind.aarch64.aapcs64.Call α} (h : rind.aarch64.RsaMontLinked c) :
    rind.abi.Possible c := by cases h <;> exact rind.aarch64.aapcs64.CallDesc.possible _
theorem rind.aarch64.argon2_possible {α} {c : rind.aarch64.aapcs64.Call α} (h : rind.aarch64.Argon2Linked c) :
    rind.abi.Possible c := by cases h <;> exact rind.aarch64.aapcs64.CallDesc.possible _
theorem rind.aarch64.mldsa_possible {α} {c : rind.aarch64.aapcs64.Call α} (h : rind.aarch64.MlDsaLinked c) :
    rind.abi.Possible c := by cases h <;> exact rind.aarch64.aapcs64.CallDesc.possible _
theorem rind.aarch64.pointSelect_possible {α} {c : rind.aarch64.aapcs64.Call α} (h : rind.aarch64.PointSelectLinked c) :
    rind.abi.Possible c := by cases h <;> exact rind.aarch64.aapcs64.CallDesc.possible _
theorem rind.aarch64.aes_possible {α} {c : rind.aarch64.aapcs64.Call α} (h : rind.aarch64.AesLinked c) :
    rind.abi.Possible c := by cases h <;> exact rind.aarch64.aapcs64.CallDesc.possible _
theorem rind.aarch64.aesGcm_possible {α} {c : rind.aarch64.aapcs64.Call α} (h : rind.aarch64.AesGcmLinked c) :
    rind.abi.Possible c := by cases h <;> exact rind.aarch64.aapcs64.CallDesc.possible_with
theorem rind.aarch64.aesGcmShort_possible {α} {c : rind.aarch64.aapcs64.Call α}
    (h : rind.aarch64.AesGcmShortLinked c) : rind.abi.Possible c := by
  cases h <;> exact rind.aarch64.aapcs64.CallDesc.possible_with
theorem rind.aarch64.ghashNeon_possible {α} {c : rind.aarch64.aapcs64.Call α} (h : rind.aarch64.GhashNeonLinked c) :
    rind.abi.Possible c := by cases h <;> exact rind.aarch64.aapcs64.CallDesc.possible _
theorem rind.aarch64.ghashPmull_possible {α} {c : rind.aarch64.aapcs64.Call α} (h : rind.aarch64.GhashPmullLinked c) :
    rind.abi.Possible c := by cases h <;> exact rind.aarch64.aapcs64.CallDesc.possible _
theorem rind.aarch64.sha256_possible {α} {c : rind.aarch64.aapcs64.Call α} (h : rind.aarch64.Sha256Linked c) :
    rind.abi.Possible c := by cases h <;> exact rind.aarch64.aapcs64.CallDesc.possible _
theorem rind.aarch64.sha1_possible {α} {c : rind.aarch64.aapcs64.Call α} (h : rind.aarch64.Sha1Linked c) :
    rind.abi.Possible c := by cases h <;> exact rind.aarch64.aapcs64.CallDesc.possible _

-- Standalone assembly contracts pinned outside the Rust witness inventories.
#check_spec_boundary rind.aarch64.aapcs64_call.chacha20poly1305
#check_spec_boundary rind.aarch64.aapcs64_call.compare using rind.aarch64.compare_possible
#check_spec_boundary rind.aarch64.aapcs64_call.mixadd using rind.aarch64.mixadd_possible
#check_spec_boundary rind.aarch64.aapcs64_call.mldsa using rind.aarch64.mldsa_possible
#check_spec_boundary rind.aarch64.aapcs64_call.vgchacha20 using rind.aarch64.VgChaCha20Linked.possible
#check_spec_boundary rind.aarch64.aapcs64_call.vgchacha20poly1305 using rind.aarch64.VgChaCha20Poly1305Linked.possible
#check_spec_boundary rind.aarch64.aapcs64_call.vgrsa using rind.aarch64.VgRsaLinked.possible
#check_spec_boundary rind.aarch64.aapcs64_call.vgsha512 using rind.aarch64.VgSha512Linked.possible
#check_spec_boundary rind.aarch64.aapcs64_call.vgpbkdf2 using rind.aarch64.VgPbkdf2Linked.possible
#check_spec_boundary rind.aarch64.aapcs64_call.vgp256 using rind.aarch64.VgP256Linked.possible
#check_spec_boundary rind.aarch64.aapcs64_call.vgp384 using rind.aarch64.VgP384Linked.possible
#check_spec_boundary rind.aarch64.aapcs64_call.aes using rind.aarch64.aes_possible
#check_spec_boundary rind.aarch64.aapcs64_call.aesgcm using rind.aarch64.aesGcm_possible
#check_spec_boundary rind.aarch64.aapcs64_call.aesgcmshort using rind.aarch64.aesGcmShort_possible
#check_spec_boundary rind.aarch64.aapcs64_call.argon2 using rind.aarch64.argon2_possible
#check_spec_boundary rind.aarch64.aapcs64_call.pointselect using rind.aarch64.pointSelect_possible
#check_spec_boundary rind.aarch64.aapcs64_call.ghashneon using rind.aarch64.ghashNeon_possible
#check_spec_boundary rind.aarch64.aapcs64_call.ghashpmull using rind.aarch64.ghashPmull_possible
#check_spec_boundary rind.aarch64.aapcs64_call.rsamont using rind.aarch64.rsamont_possible
#check_spec_boundary rind.aarch64.aapcs64_call.sha1 using rind.aarch64.sha1_possible
#check_spec_boundary rind.aarch64.aapcs64_call.sha256 using rind.aarch64.sha256_possible
#check_spec_boundary rind.aarch64.aapcs64_call.vpaes using rind.aarch64.vpaes.possible
#check_spec_boundary rind.aarch64.aesBlock.correct
#check_spec_boundary rind.aarch64.aesBlock.constant_time
#check_spec_boundary rind.aarch64.aesBlock.expand_correct
#check_spec_boundary rind.aarch64.aesBlock.expand_constant_time
#check_spec_boundary rind.aarch64.aesBlock.expand192_correct
#check_spec_boundary rind.aarch64.aesBlock.expand192_constant_time
#check_spec_boundary rind.aarch64.aesBlock.expand256_correct
#check_spec_boundary rind.aarch64.aesBlock.expand256_constant_time
#check_spec_boundary rind.aarch64.aesBlock.invert_correct
#check_spec_boundary rind.aarch64.aesBlock.invert_constant_time
#check_spec_boundary rind.aarch64.aesBlock.ctr8_correct
#check_spec_boundary rind.aarch64.aesBlock.ctr8_constant_time
#check_spec_boundary rind.aarch64.aesBlock.cbcEnc_correct
#check_spec_boundary rind.aarch64.aesBlock.cbcEnc_constant_time
#check_spec_boundary rind.aarch64.aesBlock.cbcDec_correct
#check_spec_boundary rind.aarch64.aesBlock.cbcDec_constant_time
#check_spec_boundary rind.aarch64.aesBlock.block_sail
#check_spec_boundary rind.aarch64.aesBlock.invert_sail
#check_spec_boundary rind.aarch64.aesBlock.expand_sail
#check_spec_boundary rind.aarch64.aesBlock.ctr8_sail
#check_spec_boundary rind.aarch64.aesBlock.cbc_sail
#check_spec_boundary rind.aarch64.gcm8x192.enc_constant_time
#check_spec_boundary rind.aarch64.gcm8x192.dec_constant_time
#check_spec_boundary rind.aarch64.gcm8x192.enc_correct
#check_spec_boundary rind.aarch64.gcm8x192.dec_correct
#check_spec_boundary rind.aarch64.gcm8x192.sail
#check_spec_boundary rind.aarch64.gcmShort.correct
#check_spec_boundary rind.aarch64.gcmShort.constant_time
#check_spec_boundary rind.aarch64.gcmShort.sail
#check_spec_boundary rind.aarch64.bignumCmpLt.constant_time
#check_spec_boundary rind.aarch64.bignumEq.constant_time
#check_spec_boundary rind.aarch64.bignumModAdd.constant_time
#check_spec_boundary rind.aarch64.bignumModSub.constant_time
#check_spec_boundary rind.aarch64.bignumMux.constant_time
#check_spec_boundary rind.aarch64.bn.bn_mul4x_mont_correct
#check_spec_boundary rind.aarch64.bn.bn_mul_mont_correct
#check_spec_boundary rind.aarch64.bn.bn_mul_mont_sail
#check_spec_boundary rind.aarch64.bn.bn_mul_mont_generic_correct
#check_spec_boundary rind.aarch64.chacha20poly1305asm.seal_constant_time
#check_spec_boundary rind.aarch64.chacha20poly1305asm.open_constant_time
#check_spec_boundary rind.aarch64.chacha20poly1305asm.open_correct
#check_spec_boundary rind.aarch64.chacha20poly1305asm.seal_correct
#check_spec_boundary rind.aarch64.chacha20poly1305asm.open_sail
#check_spec_boundary rind.aarch64.chacha20poly1305asm.seal_sail
#check_spec_boundary rind.aarch64.compare.ct_compare_16_sail
#check_spec_boundary rind.aarch64.compare.ct_compare_bytes_sail
#check_spec_boundary rind.aarch64.ghashNeon.gcm_ghash_neon_correct
#check_spec_boundary rind.aarch64.ghashNeon.init_constant_time
#check_spec_boundary rind.aarch64.ghashNeon.constant_time
#check_spec_boundary rind.aarch64.ghashNeon.init_correct
#check_spec_boundary rind.aarch64.ghashNeon.init_sail
#check_spec_boundary rind.aarch64.ghashNeon.ghash_sail
#check_spec_boundary rind.aarch64.ghashPmull.init_correct
#check_spec_boundary rind.aarch64.ghashPmull.init_constant_time
#check_spec_boundary rind.aarch64.ghashPmull.gcm_ghash_pmull_correct
#check_spec_boundary rind.aarch64.ghashPmull.constant_time
#check_spec_boundary rind.aarch64.ghashPmull.init_sail
#check_spec_boundary rind.aarch64.ghashPmull.ghash_sail
#check_spec_boundary rind.aarch64.pointSelect.sail
#check_spec_boundary rind.aarch64.mix.p256_sail
#check_spec_boundary rind.aarch64.mix.p384_sail
#check_spec_boundary rind.aarch64.argon2.sail
#check_spec_boundary rind.aarch64.sha256hw.sha256_block_data_order_hw_correct
#check_spec_boundary rind.aarch64.sha256Scalar.sha256_block_data_order_nohw_correct
#check_spec_boundary rind.aarch64.sha256hw.sha256_block_data_order_hw_sail
#check_spec_boundary rind.aarch64.sha256Scalar.sha256_block_data_order_nohw_sail
#check_spec_boundary rind.aarch64.sha256x4.sha256_compress_x4_sail
#check_spec_boundary rind.aarch64.sha1Nohw.contract
#check_spec_boundary rind.aarch64.sha1Hw.contract
#check_spec_boundary rind.aarch64.sha1.nohw_constant_time
#check_spec_boundary rind.aarch64.sha1.hw_constant_time
#check_spec_boundary rind.aarch64.vpaes.block_correct
#check_spec_boundary rind.aarch64.vpaes.setKey_constant_time
#check_spec_boundary rind.aarch64.vpaes.core_constant_time
#check_spec_boundary rind.aarch64.vpaes.encrypt_constant_time
#check_spec_boundary rind.aarch64.vpaes.decrypt_constant_time
#check_spec_boundary rind.aarch64.vpaes.mode_constant_time
#check_spec_boundary rind.aarch64.vpaes.empty_constant_time
#check_spec_boundary rind.aarch64.vpaes.setKey_correct
#check_spec_boundary rind.aarch64.vpaes.ModePre.run
#check_spec_boundary rind.aarch64.vpaes.empty_run
#check_spec_boundary rind.aarch64.vpaes.block_direct
#check_spec_boundary rind.aarch64.vpaes.linked_entry
#check_spec_boundary rind.aarch64.vpaes.linked_output
#check_spec_boundary ArmPilot.Routine.vpaesSetKeyDirect
#check_spec_boundary ArmPilot.Routine.vpaesModeDirect
#check_spec_boundary ArmPilot.Routine.vpaesEmptyDirect

-- The calls' timing depends on the stack pointer, their pointers and any length alone.
namespace rind.aarch64
open VG aapcs64
theorem acc.timing {n p} {code : Code} (h : ArmPilot.Routine.SailBlockCT p (Pre n) Pub)
    (words : object code.body = ArmPilot.Routine.inlineObject p) (block : code.inline = true) :
    code.ConstantTime (Described (Pre n)) (Public [0, 1, 2]) :=
  block_constant_time h words (fun rel rel' _ same =>
    ⟨same.gpr rel rel', same.gpr rel rel', same.gpr rel rel', same.sp rel rel'⟩) block
theorem acc.l4_constant_time : release.mldsa_pointwise_acc_l4.mldsa_pointwise_acc_l4.ConstantTime
    (Described (Pre 4)) (Public [0, 1, 2]) := acc.timing l4_sail.2.1 (by release_words) rfl
theorem acc.l5_constant_time : release.mldsa_pointwise_acc_l5.mldsa_pointwise_acc_l5.ConstantTime
    (Described (Pre 5)) (Public [0, 1, 2]) := acc.timing l5_sail.2.1 (by release_words) rfl
theorem acc.l7_constant_time : release.mldsa_pointwise_acc_l7.mldsa_pointwise_acc_l7.ConstantTime
    (Described (Pre 7)) (Public [0, 1, 2]) := acc.timing l7_sail.2.1 (by release_words) rfl

/-- As `constant_time`, for a proof that names its public registers in a mask and its statics by symbol. -/
theorem masked_constant_time {code : Code} {c : Prog asm.I} {β : Type} {m} {names : List String} {Pre : β → asm.S → Prop} {Post}
    (rs : List (Fin 31)) (h : ArmPilot.Routine.SailContract c (taint.Agree names ⟨m, false⟩) Pre Post)
    (words : object code.body = ⟨Rind.AArch64.function c⟩ := by release_words)
    (pub : ((List.range 31).map taint.regOf).all (fun r =>
      (⟨m, false⟩ : taint.Taint).pub r → rs.any (·.val == r.index)) = true := by decide)
    (fn : code.inline = false := by rfl) :
    code.ConstantTime (Described fun s => ∃ x, Pre x s) (Public rs) :=
  constant_time h.constant_time words (fun rel rel' syms same => ⟨fun r hr => same.gpr rel rel' (of_decide_eq_true
    (List.all_eq_true.mp pub r (by cases r <;> decide)) hr), nofun, same.sp rel rel', by simp [syms]⟩) fn
theorem pointSelect.sail_constant_time : release.bignum_point_select.bignum_aff_point_select_p521_neon.ConstantTime
    (Described fun s => ∃ _ : Unit, Pre s) (Public [0, 1]) := masked_constant_time _ sail

-- GHASH's key, table, hash and blocks may differ.
theorem ghashNeon.init_timing : release.ghash_neon_armv8.gcm_init_neon.ConstantTime
    (Described fun s => ∃ _ : Unit, InitPre s) (aapcs64.Public [0, 1]) := masked_constant_time _ init_sail init_released
theorem ghashNeon.timing : release.ghash_neon_armv8.gcm_ghash_neon.ConstantTime
    (Described fun s => ∃ x : BitVec 128 × List (BitVec 128), Pre s x.1 x.2) (aapcs64.Public [0, 1, 2, 3]) :=
  masked_constant_time _ ghash_sail ghash_released
theorem ghashPmull.init_timing : release.ghash_pmull.gcm_init_pmull.ConstantTime
    (Described fun s => ∃ _ : Unit, InitPre s) (Public [0, 1]) := masked_constant_time _ init_sail pmull.init_released
theorem ghashPmull.timing : release.ghash_pmull.gcm_ghash_pmull.ConstantTime
    (Described fun s => ∃ x : BitVec 128 × List (BitVec 128), Pre s x.1 x.2) (Public [0, 1, 2, 3]) :=
  masked_constant_time _ ghash_sail pmull.ghash_released

-- SHA-256's proofs name K256's address public too, which the loaded image fixes.
theorem sha256.timing {code : Code} {p Pre} (h : ArmPilot.Routine.SailCT p Pre sha256hw.Pub)
    (words : object code.body = ⟨Rind.AArch64.function p⟩) (fn : code.inline = false) :
    code.ConstantTime (Described Pre) (Public [0, 1, 2]) :=
  constant_time h words (fun rel rel' syms same =>
    ⟨same.gpr rel rel', same.gpr rel rel', same.gpr rel rel', same.sp rel rel', by rw [syms]⟩) fn
theorem sha256hw.sail_constant_time : release.sha256.sha256_block_data_order_hw.ConstantTime (Described Pre)
    (Public [0, 1, 2]) := sha256.timing sha256_block_data_order_hw_sail.2.1 released rfl
theorem sha256Scalar.sail_constant_time : release.sha256.sha256_block_data_order_nohw.ConstantTime (Described Pre)
    (Public [0, 1, 2]) := sha256.timing sha256_block_data_order_nohw_sail.2.1 released rfl
theorem sha256x4.sail_constant_time : release.sha256x8.sha256_compress_x4.ConstantTime (Described Pre)
    (Public [0, 1, 2, 3, 4, 5]) :=
  aapcs64.constant_time sha256_compress_x4_sail.2.1 released fun rel rel' syms same =>
    ⟨same.gpr rel rel', same.gpr rel rel', same.gpr rel rel', same.gpr rel rel', same.gpr rel rel', same.gpr rel rel',
      same.sp rel rel', by rw [syms]⟩
theorem sha1.nohw_timing : release.sha1.sha1_block_data_order_nohw.ConstantTime (fun s => sha1Nohw.Pre s.cpu)
    sha1.Public := words_constant_time (Pre := fun s => sha1Nohw.Pre s.cpu) nohw_constant_time nohw_released
theorem sha1.hw_timing : release.sha1.sha1_block_data_order_hw.ConstantTime
    (fun s => sha1Hw.Pre s.cpu (s.image.symbols tableName)) sha1.Public :=
  words_constant_time (Pre := fun s => sha1Hw.Pre s.cpu (s.image.symbols tableName)) hw_constant_time hw_released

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
timed invert128 release.aes.aes128_invert_asm (InvertPre .AES_128) [0] (invert_sail .AES_128)
timed invert192 release.aes.aes192_invert_asm (InvertPre .AES_192) [0] (invert_sail .AES_192)
timed invert256 release.aes.aes256_invert_asm (InvertPre .AES_256) [0] (invert_sail .AES_256)
timed expand128 release.aes.aes128_expand_asm (ExpandPre .AES_128) [0, 1] (expand_sail .AES_128)
timed expand192 release.aes.aes192_expand_asm (ExpandPre .AES_192) [0, 1] (expand_sail .AES_192)
timed expand256 release.aes.aes256_expand_asm (ExpandPre .AES_256) [0, 1] (expand_sail .AES_256)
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
-- The blocks, keys, table, counter and tag may differ, but not how many blocks there are.
theorem gcm8x192.enc_timing : release.aes_gcm.aesv8_gcm_8x_enc_192.ConstantTime
    (Described fun s => ∃ x : Input, KernelPre s x.n x.nonce x.c x.k x.H x.tag) (Public [0, 1, 2, 3, 4, 5, 6]) :=
  masked_constant_time _ (sail true) enc_released
theorem gcm8x192.dec_timing : release.aes_gcm.aesv8_gcm_8x_dec_192.ConstantTime
    (Described fun s => ∃ x : Input, KernelPre s x.n x.nonce x.c x.k x.H x.tag) (Public [0, 1, 2, 3, 4, 5, 6]) :=
  masked_constant_time _ (sail false) dec_released
-- The counter block, keys, table, AAD and message may differ, but not the lengths.
namespace gcmShort
local macro "timed " thm:ident code:ident n:term:max dec:ident words:ident : command =>
  `(theorem $thm : ($code).ConstantTime (Described fun s => ∃ x : Input, Pre $n x.rk x.H x.alen x.len s)
      (Public [2, 3, 4, 5, 6, 7]) := masked_constant_time _ (sail $dec (by simp)) $words)
timed seal128 release.aes_gcm_short.aes128_gcm_short_seal 10 false short.seal128_released
timed open128 release.aes_gcm_short.aes128_gcm_short_open 10 true short.open128_released
timed seal192 release.aes_gcm_short.aes192_gcm_short_seal 12 false short.seal192_released
timed open192 release.aes_gcm_short.aes192_gcm_short_open 12 true short.open192_released
timed seal256 release.aes_gcm_short.aes256_gcm_short_seal 14 false short.seal256_released
timed open256 release.aes_gcm_short.aes256_gcm_short_open 14 true short.open256_released
end gcmShort
open rind.argon2.low.generic.argon2 in
abbrev argon2.Blocks := Argon2Block × Argon2Block × Option Argon2Block
theorem argon2.sha3_constant_time : release.argon2.sha3.ConstantTime
    (Described fun s => ∃ b : Blocks, Layout true b.1 b.2.1 b.2.2 s) (Public [0, 1, 2, 3]) :=
  masked_constant_time _ (argon2.sail true)
theorem argon2.neon_constant_time : release.argon2.neon.ConstantTime
    (Described fun s => ∃ b : Blocks, Layout false b.1 b.2.1 b.2.2 s) (Public [0, 1, 2, 3]) :=
  masked_constant_time _ (argon2.sail false)

-- The limbs, the compared bytes and the product's words may differ.
theorem mix.timing {code : Code} {p Pre} (h : ArmPilot.Routine.SailBlockCT p Pre Pub)
    (words : object code.body = ArmPilot.Routine.inlineObject p) (block : code.inline = true) :
    code.ConstantTime (Described Pre) (Public [0, 1, 2]) :=
  block_constant_time h words (fun rel rel' _ same =>
    ⟨same.gpr rel rel', same.gpr rel rel', same.gpr rel rel', same.sp rel rel'⟩) block
theorem mix.p256_constant_time : release.p256_montjmixadd.p256_montjmixadd.ConstantTime (Described (Pre .p256))
    (Public [0, 1, 2]) := mix.timing p256_sail.2.1 mix.p256_released rfl
theorem mix.p384_constant_time : release.p384_montjmixadd.p384_montjmixadd.ConstantTime (Described (Pre .p384))
    (Public [0, 1, 2]) := mix.timing p384_sail.2.1 mix.p384_released rfl
theorem compare.ct_compare_16_constant_time : release.cpu.ct_compare_16.ConstantTime (Described FixedPre)
    (Public []) := block_constant_time ct_compare_16_sail.2.1 (by release_words) fun _ _ _ _ => trivial
theorem bn.bn_mul_mont_constant_time : release.mont.bn_mul_mont.ConstantTime
    (fun s => ∃ rd wr, DispatchPre (seen ⟨s.image.model, s.cpu⟩ rd wr)) Public :=
  words_constant_time (Pre := fun s => ∃ rd wr, DispatchPre (seen s rd wr)) bn_mul_mont_sail.2 montCall.released
end rind.aarch64

namespace rind.aarch64
meta def timings : List Lean.Name :=
  [``acc.l4_constant_time, ``acc.l5_constant_time, ``acc.l7_constant_time, ``pointSelect.sail_constant_time,
   ``aesBlock.encrypt128, ``aesBlock.encrypt192, ``aesBlock.encrypt256, ``aesBlock.decrypt128,
   ``aesBlock.decrypt192, ``aesBlock.decrypt256, ``aesBlock.invert128, ``aesBlock.invert192,
   ``aesBlock.invert256, ``aesBlock.expand128, ``aesBlock.expand192, ``aesBlock.expand256, ``aesBlock.ctr128,
   ``aesBlock.ctr192, ``aesBlock.ctr256, ``aesBlock.cbcEnc128, ``aesBlock.cbcEnc192, ``aesBlock.cbcEnc256,
   ``aesBlock.cbcDec128, ``aesBlock.cbcDec192, ``aesBlock.cbcDec256, ``sha256hw.sail_constant_time,
   ``sha256Scalar.sail_constant_time, ``sha256x4.sail_constant_time, ``sha1.nohw_timing,
   ``sha1.hw_timing, ``argon2.sha3_constant_time, ``argon2.neon_constant_time, ``mix.p256_constant_time,
   ``mix.p384_constant_time, ``compare.ct_compare_16_constant_time, ``bn.bn_mul_mont_constant_time,
   ``ghashNeon.init_timing, ``ghashNeon.timing, ``ghashPmull.init_timing, ``ghashPmull.timing,
   ``gcm8x192.enc_timing, ``gcm8x192.dec_timing, ``gcmShort.seal128, ``gcmShort.open128, ``gcmShort.seal192,
   ``gcmShort.open192, ``gcmShort.seal256, ``gcmShort.open256]

meta def checkCalls (claims : List Lean.Name) : Lean.Elab.Command.CommandElabM Unit :=
  Lean.Elab.Command.liftTermElabM <| rind.checkTimed `Rind.Aarch64.Generated.AssemblyLinked
    ([``aapcs64.CallDesc.call, ``aapcs64.CallDesc.callUsize, ``aapcs64.CallDesc.callWith].map (·, ``Code.ConstantTime, 0)) claims

run_cmd checkCalls timings

-- A constant-time proof over RindIsa's `Exec` does not time a call on Arm's machine.
/-- error: rind.aarch64.pointSelectCall has no constant-time theorem -/
#guard_msgs in
run_cmd checkCalls (``pointSelect.constant_time :: timings.erase ``pointSelect.sail_constant_time)
/-- error: rind.aarch64.l7Call has no constant-time theorem -/
#guard_msgs in
run_cmd checkCalls (``MlDsaCt.pointwise_acc_l7_ct :: timings.erase ``acc.l7_constant_time)

-- Neither does a claim about other words time a call on the words it names.
/-- error: rind.aarch64.sha1HwCall has no constant-time theorem -/
#guard_msgs in
run_cmd checkCalls (timings.erase ``sha1.hw_timing)
end rind.aarch64

-- An axiom pin alone cannot detect extra constructors hidden in its type.
-- Check a binding from each of the three former tables.
open rind.aarch64 in
run_cmd do
  let deps ← Lean.Elab.Command.liftCoreM <| rind.checkSpecBoundary ``aapcs64_call.mldsa {}
  for other in [``compare16Call, ``chacha20_init_call, ``gcm192EncCall] do
    if deps.contains other then throwError "ML-DSA depends on unrelated binding {other}"
