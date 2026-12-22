module
import Rind.SpecBoundary
import all Rind.X86_64.Abi
import all Rind.X86_64.AesCbcVaesAsm
import all Rind.X86_64.AesGcmAvx2Asm
import all Rind.X86_64.AesGcmAvx2Update
import all Rind.X86_64.AesGcmAvx512Asm
import all Rind.X86_64.AesGcmAvx512Update
import all Rind.X86_64.AffineProof
import all Rind.X86_64.AffineTrace
import all Rind.X86_64.Argon2Avx2Asm
import all Rind.X86_64.Argon2Ssse3Asm
import all Rind.X86_64.Argon2Avx512Asm
import all Rind.X86_64.Argon2Avx2Correct
import all Rind.X86_64.Argon2Ssse3Correct
import all Rind.X86_64.Argon2Avx512Correct
import all Rind.X86_64.ChaCha20Poly1305Asm
import all Rind.X86_64.ChaCha20Poly1305Correct
import all Rind.X86_64.ChaCha20Ssse3
import all Rind.X86_64.ChaCha20Ssse3Proof
import all Rind.X86_64.GcmInitAvx2
import all Rind.X86_64.GcmInitAvx512
import all Rind.X86_64.KeccakPermuteCt
import all Rind.X86_64.KeccakPermuteProof
import all Rind.X86_64.KeccakStore
import all Rind.X86_64.MontNohwProof
import all Rind.X86_64.Mul4xProof
import all Rind.X86_64.Mulx4xProof
import all Rind.X86_64.PolyHashAdProof
import all Rind.X86_64.Sha256x8Ct
import all Rind.X86_64.Sha256x8Proof
import all Rind.X86_64.Sha2Proof
import all Rind.X86_64.Sqr8xInternal
import all Rind.X86_64.Sqrx8xInternal
import all Rind.X86_64.VaesApi

-- Standalone assembly contracts pinned outside the Rust witness inventories.
#check_spec_boundary rind.x86_64.sysv_x86_64_call.affine
#check_spec_boundary rind.x86_64.sysv_x86_64_call.chacha20
#check_spec_boundary rind.x86_64.sysv_x86_64_call.chacha20poly1305
#check_spec_boundary rind.x86_64.sysv_x86_64_call.compare
#check_spec_boundary rind.x86_64.sysv_x86_64_call.keccak
#check_spec_boundary rind.x86_64.sysv_x86_64_call.mixadd
#check_spec_boundary rind.x86_64.sysv_x86_64_call.mldsa
#check_spec_boundary rind.x86_64.sysv_x86_64_call.rsamont
#check_spec_boundary rind.x86_64.sysv_x86_64_call.sha256x8
#check_spec_boundary rind.x86_64.sysv_x86_64_call.vgchacha20
#check_spec_boundary rind.x86_64.sysv_x86_64_call.vgchacha20poly1305
#check_spec_boundary rind.x86_64.sysv_x86_64_call.vgpoly1305
#check_spec_boundary rind.x86_64.sysv_x86_64_call.vghmac
#check_spec_boundary rind.x86_64.sysv_x86_64_call.argon2
#check_spec_boundary rind.x86_64.sysv_x86_64_call.copyrow
#check_spec_boundary rind.x86_64.sysv_x86_64_call.ghash
#check_spec_boundary rind.x86_64.sysv_x86_64_call.vaescbc
#check_spec_boundary rind.x86_64.sysv_x86_64_call.vpaes
#check_spec_boundary rind.x86_64.aescbcvaesasm.constant_time
#check_spec_boundary rind.x86_64.aesgcmavx2asm.enc_update_constant_time
#check_spec_boundary rind.x86_64.aesgcmavx2asm.dec_update_constant_time
#check_spec_boundary rind.x86_64.aesgcmavx2asm.update
#check_spec_boundary rind.x86_64.aesgcmavx512asm.enc_update_constant_time
#check_spec_boundary rind.x86_64.aesgcmavx512asm.dec_update_constant_time
#check_spec_boundary rind.x86_64.aesgcmavx512asm.update
#check_spec_boundary rind.x86_64.affine.affine_correct
#check_spec_boundary rind.x86_64.affine.affinex_correct
#check_spec_boundary rind.x86_64.affine.constant_time
#check_spec_boundary rind.x86_64.argon2avx2asm.constant_time
#check_spec_boundary rind.x86_64.argon2ssse3asm.constant_time
#check_spec_boundary rind.x86_64.argon2avx512asm.constant_time
#check_spec_boundary rind.x86_64.argon2avx2asm.correct
#check_spec_boundary rind.x86_64.argon2ssse3asm.correct
#check_spec_boundary rind.x86_64.argon2avx512asm.correct
#check_spec_boundary rind.x86_64.chacha20poly1305asm.seal_avx2_constant_time
#check_spec_boundary rind.x86_64.chacha20poly1305asm.open_avx2_constant_time
#check_spec_boundary rind.x86_64.chacha20poly1305asm.seal_sse_constant_time
#check_spec_boundary rind.x86_64.chacha20poly1305asm.open_sse_constant_time
#check_spec_boundary rind.x86_64.chacha20poly1305asm.Entry.correct
#check_spec_boundary rind.x86_64.chacha20ssse3.constant_time
#check_spec_boundary rind.x86_64.chacha20ssse3.chacha20_ctr32_ssse3_4x_correct
#check_spec_boundary rind.x86_64.gcm_init_avx2.gcm_init_vpclmulqdq_avx2_correct
#check_spec_boundary rind.x86_64.gcm_init_avx512.gcm_init_vpclmulqdq_avx512_correct
#check_spec_boundary rind.x86_64.keccakPermute.constant_time
#check_spec_boundary rind.x86_64.keccakPermute.permute_correct
#check_spec_boundary rind.x86_64.keccakStore.store_correct
#check_spec_boundary rind.x86_64.montNohw.bn_mul_mont_nohw_correct
#check_spec_boundary rind.x86_64.mul4x.bn_mul4x_mont_correct
#check_spec_boundary rind.x86_64.mulx4x.bn_mulx4x_mont_correct
#check_spec_boundary rind.x86_64.polyhashad.poly_hash_ad_internal_correct
#check_spec_boundary rind.x86_64.sha2asm.correct
#check_spec_boundary rind.x86_64.sha256x8.constant_time
#check_spec_boundary rind.x86_64.sha256x8.compress_correct
#check_spec_boundary rind.x86_64.sqr8x.bn_sqr8x_internal_correct
#check_spec_boundary rind.x86_64.sqr8xmont.bn_sqr8x_mont_correct
#check_spec_boundary rind.x86_64.sqrx8x.bn_sqrx8x_internal_correct
#check_spec_boundary rind.x86_64.sqrx8xmont.bn_sqrx8x_mont_correct
#check_spec_boundary rind.x86_64.aes_gcm_seal_avx2
#check_spec_boundary rind.x86_64.aes_gcm_seal_avx512
#check_spec_boundary rind.x86_64.aes_gcm_open_separate_tag_avx512

-- An axiom pin alone cannot detect extra constructors hidden in its type.
-- Check a binding from each of the three former tables.
open rind.x86_64 in
run_cmd do
  let deps ← Lean.Elab.Command.liftCoreM <| rind.checkSpecBoundary ``sysv_x86_64_call.mldsa {}
  for other in [``compare16Call, ``chacha20_init_call, ``ssse3.invocation] do
    if deps.contains other then throwError "ML-DSA depends on unrelated binding {other}"
