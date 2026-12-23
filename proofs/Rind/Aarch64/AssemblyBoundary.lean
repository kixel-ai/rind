module
import Rind.SpecBoundary
import all Rind.Aarch64.Abi
import all Rind.Aarch64.AesBlock
import all Rind.Aarch64.AesCbc
import all Rind.Aarch64.AesCtr8
import all Rind.Aarch64.AesGcm8x192Asm
import all Rind.Aarch64.AesGcm8x192Kernel
import all Rind.Aarch64.AesGcm8x192Sail
import all Rind.Aarch64.AesGcm8x192Witness
import all Rind.Aarch64.AesGcmShortSail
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
import all Rind.Aarch64.GhashPmullAsm
import all Rind.Aarch64.GhashPmullSail
import all Rind.Aarch64.PointSelectSail
import all Rind.Aarch64.Sha256HwAsm
import all Rind.Aarch64.Sha256ScalarAsm
import all Rind.Aarch64.Sha1NohwRoutine
import all Rind.Aarch64.Sha1HwRoutine
import all Rind.Aarch64.Sha1Sail
import all Rind.Aarch64.Sha1Witness
import all Rind.Aarch64.VpaesBlock
import all Rind.Aarch64.VpaesCt
import all Rind.Aarch64.VpaesModes
import all Rind.Aarch64.VpaesSetKey
import all Rind.Aarch64.VpaesBinding
import all Rind.Aarch64.VpaesCallsSail
import all Rind.Aarch64.VpaesWitness

-- Standalone assembly contracts pinned outside the Rust witness inventories.
#check_spec_boundary rind.aarch64.aapcs64_call.chacha20poly1305
#check_spec_boundary rind.aarch64.aapcs64_call.compare
#check_spec_boundary rind.aarch64.aapcs64_call.mixadd
#check_spec_boundary rind.aarch64.aapcs64_call.mldsa
#check_spec_boundary rind.aarch64.aapcs64_call.vgchacha20
#check_spec_boundary rind.aarch64.aapcs64_call.vgchacha20poly1305
#check_spec_boundary rind.aarch64.aapcs64_call.vgrsa
#check_spec_boundary rind.aarch64.aapcs64_call.vgsha512
#check_spec_boundary rind.aarch64.aapcs64_call.vgpbkdf2
#check_spec_boundary rind.aarch64.aapcs64_call.vgp256
#check_spec_boundary rind.aarch64.aapcs64_call.vgp384
#check_spec_boundary rind.aarch64.aapcs64_call.aesgcm
#check_spec_boundary rind.aarch64.aapcs64_call.aesgcmshort
#check_spec_boundary rind.aarch64.aapcs64_call.argon2
#check_spec_boundary rind.aarch64.aapcs64_call.pointselect
#check_spec_boundary rind.aarch64.aapcs64_call.ghashneon
#check_spec_boundary rind.aarch64.aapcs64_call.ghashpmull
#check_spec_boundary rind.aarch64.aapcs64_call.rsamont
#check_spec_boundary rind.aarch64.aapcs64_call.sha1
#check_spec_boundary rind.aarch64.aapcs64_call.vpaes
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
#check_spec_boundary rind.aarch64.gcm8x192.enc_constant_time
#check_spec_boundary rind.aarch64.gcm8x192.dec_constant_time
#check_spec_boundary rind.aarch64.gcm8x192.enc_correct
#check_spec_boundary rind.aarch64.gcm8x192.dec_correct
#check_spec_boundary rind.aarch64.gcm8x192.sail
#check_spec_boundary rind.aarch64.gcm8x192.linked_entry
#check_spec_boundary rind.aarch64.gcm8x192.linked_output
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
#check_spec_boundary rind.aarch64.sha256hw.sha256_block_data_order_hw_correct
#check_spec_boundary rind.aarch64.sha256Scalar.sha256_block_data_order_nohw_correct
#check_spec_boundary rind.aarch64.sha1Nohw.contract
#check_spec_boundary rind.aarch64.sha1Hw.contract
#check_spec_boundary rind.aarch64.sha1.nohw_paired
#check_spec_boundary rind.aarch64.sha1.hw_paired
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

-- An axiom pin alone cannot detect extra constructors hidden in its type.
-- Check a binding from each of the three former tables.
open rind.aarch64 in
run_cmd do
  let deps ← Lean.Elab.Command.liftCoreM <| rind.checkSpecBoundary ``aapcs64_call.mldsa {}
  for other in [``compare16Call, ``chacha20_init_call, ``gcm8x192.invocation] do
    if deps.contains other then throwError "ML-DSA depends on unrelated binding {other}"
