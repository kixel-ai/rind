module
import Rind.SpecBoundary
import Rind.X86_64.SysVProof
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
import all Rind.X86_64.CopyRow
import all Rind.X86_64.GcmInitAvx2
import all Rind.X86_64.GcmInitAvx512
import all Rind.X86_64.KeccakPermuteCt
import all Rind.X86_64.KeccakPermuteProof
import all Rind.X86_64.KeccakStore
import all Rind.X86_64.MlDsaPointAsm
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

-- A call that cannot happen, or cannot return, would make its rule prove `False`
-- (kixel-ai/rind#2552). No call built from `sysv.CallDesc` is one.
theorem rind.x86_64.copyRow_possible {α} {c : rind.abi.Call rind.x86_64.asm.I α} :
    rind.x86_64.CopyRowLinked c → (∃ s, c.entry s) ∧ ∀ s u, ∃ r, c.output s u r := by
  rintro ⟨⟩; exact ⟨rind.x86_64.sysv.entry_satisfiable _, rind.x86_64.sysv.output_satisfiable _⟩
theorem rind.x86_64.mldsa_possible {α} {c : rind.abi.Call rind.x86_64.asm.I α} :
    rind.x86_64.MlDsaLinked c → (∃ s, c.entry s) ∧ ∀ s u, ∃ r, c.output s u r := by
  rintro ⟨⟩ <;> exact ⟨rind.x86_64.sysv.entry_satisfiable _, rind.x86_64.sysv.output_satisfiable _⟩

-- The ML-DSA products' timing depends on their four pointers alone.
namespace rind.x86_64.point
open VG
def pointers (s t : asm.S) : Prop :=
  s.vg.gpr .rdi = t.vg.gpr .rdi ∧ s.vg.gpr .rsi = t.vg.gpr .rsi ∧
    s.vg.gpr .rdx = t.vg.gpr .rdx ∧ s.vg.gpr .rcx = t.vg.gpr .rcx
theorem l1_constant_time : ConstantTime asm.I (Pre 1) pointers
    (registered_program% "rind::low::x86_64::mldsa_pointwise::mldsa_pointwise") := mldsa_pointwise_correct.2.1
theorem l4_constant_time : ConstantTime asm.I (Pre 4) pointers
    (registered_program% "rind::low::x86_64::mldsa_pointwise_acc_l4::mldsa_pointwise_acc_l4") :=
  mldsa_pointwise_acc_l4_correct.2.1
theorem l5_constant_time : ConstantTime asm.I (Pre 5) pointers
    (registered_program% "rind::low::x86_64::mldsa_pointwise_acc_l5::mldsa_pointwise_acc_l5") :=
  mldsa_pointwise_acc_l5_correct.2.1
theorem l7_constant_time : ConstantTime asm.I (Pre 7) pointers
    (registered_program% "rind::low::x86_64::mldsa_pointwise_acc_l7::mldsa_pointwise_acc_l7") :=
  mldsa_pointwise_acc_l7_correct.2.1
end rind.x86_64.point

-- `#assembly_axiom` refuses a call without a constant-time theorem. Hold the
-- calls built from `sysv.CallDesc` to that too: each one's program has a theorem here.
open Lean Meta rind.x86_64.point in
run_cmd Lean.Elab.Command.liftTermElabM <| withoutExporting do
  let mut timed : List Expr := []
  for thm in [``Rind.X86_64.CopyRow.constantTime, ``l1_constant_time, ``l4_constant_time, ``l5_constant_time,
      ``l7_constant_time] do
    let claim := (← getConstInfo thm).type
    unless claim.isAppOfArity ``VG.ConstantTime 4 do throwError "{thm} is not a constant-time theorem"
    timed := claim.appArg! :: timed
  let env ← getEnv
  let some linked := env.getModuleIdx? `Rind.X86_64.Generated.AssemblyLinked | throwError "missing linkage"
  for call in env.header.moduleData[linked]!.constNames do
    let some value := (← getConstInfo call).value? | continue
    lambdaTelescope value fun _ body => do
      if body.isAppOf ``rind.x86_64.sysv.CallDesc.call then
        unless ← timed.anyM fun program => isDefEq program body.appFn!.appArg! do
          throwError "{call} has no constant-time theorem"

-- An axiom pin alone cannot detect extra constructors hidden in its type.
-- Check a binding from each of the three former tables.
open rind.x86_64 in
run_cmd do
  let deps ← Lean.Elab.Command.liftCoreM <| rind.checkSpecBoundary ``sysv_x86_64_call.mldsa {}
  for other in [``compare16Call, ``chacha20_init_call, ``ssse3.invocation] do
    if deps.contains other then throwError "ML-DSA depends on unrelated binding {other}"
