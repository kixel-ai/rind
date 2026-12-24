module
import Rind.CallBoundary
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
import all Rind.X86_64.CompareAsm
import all Rind.X86_64.CopyRow
import all Rind.X86_64.GcmInitAvx2
import all Rind.X86_64.GcmInitAvx512
import all Rind.X86_64.HashBlocks
import all Rind.X86_64.KeccakLanesProof
import all Rind.X86_64.KeccakPermuteCt
import all Rind.X86_64.KeccakPermuteProof
import all Rind.X86_64.KeccakWordsProof
import all Rind.X86_64.KeyPowers
import all Rind.X86_64.Kraken.Blocks
import all Rind.X86_64.Kraken.Calls
import all Rind.X86_64.Kraken.Oblivious
import all Rind.X86_64.MixAddProof
import all Rind.X86_64.MlDsaPointAsm
import all Rind.X86_64.MontNohwProof
import all Rind.X86_64.Mul4xProof
import all Rind.X86_64.Mulx4xProof
import all Rind.X86_64.PolyHashAdProof
import all Rind.X86_64.Power5Proof
import all Rind.X86_64.Powerx5Proof
import all Rind.X86_64.Sha1Bridge
import all Rind.X86_64.Sha1Proof
import all Rind.X86_64.Sha256Bridge
import all Rind.X86_64.Sha256ShaextBridge
import all Rind.X86_64.Sha256x8Ct
import all Rind.X86_64.Sha256x8Proof
import all Rind.X86_64.Sha2Proof
import all Rind.X86_64.Sha512Bridge
import all Rind.X86_64.Sqr8xInternal
import all Rind.X86_64.Sqrx8xInternal
import all Rind.X86_64.Ssse3Ct
import all Rind.X86_64.VaesApi

-- Each calling rule names the theorem that its calls are possible, or has a
-- line in `Rind.CallBoundary`'s `exemptions`.
instance : rind.abi.Represents (VG.Exec rind.x86_64.asm.I) := ⟨fun _ _ => True⟩
theorem rind.x86_64.argon2avx512_possible {α} {c : rind.abi.Call rind.x86_64.asm.I α} :
    rind.x86_64.Argon2Avx512Linked c → rind.abi.Possible c := by
  rintro ⟨⟩ <;> exact (rind.x86_64.sysv.possible _).imp (Exists.imp fun _ s => ⟨s, trivial⟩) fun h s u _ _ => h s u
theorem rind.x86_64.compare_possible {α} {c : rind.abi.Call rind.x86_64.asm.I α} :
    rind.x86_64.CompareLinked c → rind.abi.Possible c := by
  rintro ⟨⟩; exact (rind.x86_64.sysv.usize_possible).imp (Exists.imp fun _ s => ⟨s, trivial⟩) fun h s u _ _ => h s u
theorem rind.x86_64.copyRow_possible {α} {c : rind.abi.Call rind.x86_64.asm.I α} :
    rind.x86_64.CopyRowLinked c → rind.abi.Possible c := by
  rintro ⟨⟩; exact (rind.x86_64.sysv.possible _).imp (Exists.imp fun _ s => ⟨s, trivial⟩) fun h s u _ _ => h s u
theorem rind.x86_64.ghash_possible {α} {c : rind.abi.Call rind.x86_64.asm.I α} :
    rind.x86_64.GhashLinked c → rind.abi.Possible c := by
  rintro ⟨⟩; exact (rind.x86_64.sysv.possible _).imp (Exists.imp fun _ s => ⟨s, trivial⟩) fun h s u _ _ => h s u
theorem rind.x86_64.ghashclmul_possible {α} {c : rind.abi.Call rind.x86_64.asm.I α} :
    rind.x86_64.GhashClmulLinked c → rind.abi.Possible c := by
  rintro ⟨⟩ <;> exact (rind.x86_64.sysv.possible _).imp (Exists.imp fun _ s => ⟨s, trivial⟩) fun h s u _ _ => h s u
theorem rind.x86_64.keccak_possible {α} {c : rind.abi.Call rind.x86_64.asm.I α} :
    rind.x86_64.KeccakLinked c → rind.abi.Possible c := by
  rintro ⟨⟩ <;> exact (rind.x86_64.sysv.possible _).imp (Exists.imp fun _ s => ⟨s, trivial⟩) fun h s u _ _ => h s u
theorem rind.x86_64.mixadd_possible {α} {c : rind.abi.Call rind.x86_64.asm.I α} :
    rind.x86_64.MixAddLinked c → rind.abi.Possible c := by
  rintro ⟨⟩ <;> exact (rind.x86_64.sysv.possible _).imp (Exists.imp fun _ s => ⟨s, trivial⟩) fun h s u _ _ => h s u
theorem rind.x86_64.mldsa_possible {α} {c : rind.abi.Call rind.x86_64.asm.I α} :
    rind.x86_64.MlDsaLinked c → rind.abi.Possible c := by
  rintro ⟨⟩ <;> exact (rind.x86_64.sysv.possible _).imp (Exists.imp fun _ s => ⟨s, trivial⟩) fun h s u _ _ => h s u
theorem rind.x86_64.mont_possible {α} {c : rind.abi.Call rind.x86_64.asm.I α} :
    rind.x86_64.MontLinked c → rind.abi.Possible c := by
  rintro ⟨⟩ <;> exact (rind.x86_64.sysv.possible _).imp (Exists.imp fun _ s => ⟨s, trivial⟩) fun h s u _ _ => h s u
theorem rind.x86_64.sha1_possible {α} [rind.abi.Layout α] {c : rind.x86_64.kraken.Call α} :
    rind.x86_64.Sha1Linked c → rind.x86_64.kraken.Possible c := by
  -- The code names no symbol, so any name will do.
  have ok : Rind.X86_64.Ground.links "" rind.x86_64.kraken.Sha1Nohw.code = true := by decide +kernel
  rintro ⟨⟩; exact Rind.X86_64.Ground.possible "" (by simp [rind.x86_64.sha1NohwCall]) ok
theorem rind.x86_64.sha256_possible {α} [rind.abi.Layout α] {c : rind.x86_64.kraken.Call α} :
    rind.x86_64.Sha256Linked c → rind.x86_64.kraken.Possible c := by
  have ok : Rind.X86_64.Ground.links "K256" rind.x86_64.kraken.Sha256Nohw.code = true := by decide +kernel
  rintro ⟨⟩; exact Rind.X86_64.Ground.possible "K256" (by simp [rind.x86_64.sha256NohwCall]) ok
theorem rind.x86_64.sha512_possible {α} [rind.abi.Layout α] {c : rind.x86_64.kraken.Call α} :
    rind.x86_64.Sha512Linked c → rind.x86_64.kraken.Possible c := by
  have ok : Rind.X86_64.Ground.links "K512" rind.x86_64.kraken.Sha512Nohw.code = true := by decide +kernel
  rintro ⟨⟩; exact Rind.X86_64.Ground.possible "K512" (by simp [rind.x86_64.sha512NohwCall]) ok
theorem rind.x86_64.sha256shaext_possible {α} [rind.abi.Layout α] {c : rind.x86_64.kraken.Block α} :
    rind.x86_64.Sha256ShaextLinked c → c.Possible := by
  have ok : Rind.X86_64.Ground.links "" rind.x86_64.kraken.Sha256Shaext.code = true := by decide +kernel
  rintro ⟨⟩; exact Rind.X86_64.Ground.blockPossible "" (by simp [rind.x86_64.shaextCompressCall]) ok
theorem rind.x86_64.sha256x8_possible {α} {c : rind.abi.Call rind.x86_64.asm.I α} :
    rind.x86_64.Sha256x8Linked c → rind.abi.Possible c := by
  rintro ⟨⟩; exact (rind.x86_64.sysv.possible _).imp (Exists.imp fun _ s => ⟨s, trivial⟩) fun h s u _ _ => h s u

-- Standalone assembly contracts pinned outside the Rust witness inventories.
#check_spec_boundary rind.x86_64.sysv_x86_64_call.affine
#check_spec_boundary rind.x86_64.sysv_x86_64_call.chacha20
#check_spec_boundary rind.x86_64.sysv_x86_64_call.chacha20poly1305
#check_spec_boundary rind.x86_64.sysv_x86_64_call.compare using rind.x86_64.compare_possible
#check_spec_boundary rind.x86_64.sysv_x86_64_call.ghashclmul using rind.x86_64.ghashclmul_possible
#check_spec_boundary rind.x86_64.sysv_x86_64_call.keccak using rind.x86_64.keccak_possible
#check_spec_boundary rind.x86_64.sysv_x86_64_call.mixadd using rind.x86_64.mixadd_possible
#check_spec_boundary rind.x86_64.sysv_x86_64_call.mldsa using rind.x86_64.mldsa_possible
#check_spec_boundary rind.x86_64.sysv_x86_64_call.mont using rind.x86_64.mont_possible
#check_spec_boundary rind.x86_64.sysv_x86_64_call.rsamont
#check_spec_boundary rind.x86_64.sysv_x86_64_call.sha1 using rind.x86_64.sha1_possible
#check_spec_boundary rind.x86_64.sysv_x86_64_call.sha256 using rind.x86_64.sha256_possible
#check_spec_boundary rind.x86_64.sysv_x86_64_call.sha256shaext using rind.x86_64.sha256shaext_possible
#check_spec_boundary rind.x86_64.sysv_x86_64_call.sha256x8 using rind.x86_64.sha256x8_possible
#check_spec_boundary rind.x86_64.sysv_x86_64_call.sha512 using rind.x86_64.sha512_possible
#check_spec_boundary rind.x86_64.sysv_x86_64_call.vgchacha20
#check_spec_boundary rind.x86_64.sysv_x86_64_call.vgchacha20poly1305
#check_spec_boundary rind.x86_64.sysv_x86_64_call.vgpoly1305
#check_spec_boundary rind.x86_64.sysv_x86_64_call.vghmac
#check_spec_boundary rind.x86_64.sysv_x86_64_call.argon2
#check_spec_boundary rind.x86_64.sysv_x86_64_call.argon2avx512 using rind.x86_64.argon2avx512_possible
#check_spec_boundary rind.x86_64.sysv_x86_64_call.copyrow using rind.x86_64.copyRow_possible
#check_spec_boundary rind.x86_64.sysv_x86_64_call.ghash using rind.x86_64.ghash_possible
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
#check_spec_boundary rind.x86_64.hashBlocks.hash_blocks_correct
#check_spec_boundary rind.x86_64.keccakLanes.permute4_correct
#check_spec_boundary rind.x86_64.keccakLanes.permute8_correct
#check_spec_boundary rind.x86_64.keccakLanes.absorb8_correct
#check_spec_boundary rind.x86_64.keccakLanes.digests4_correct
#check_spec_boundary rind.x86_64.keccakLanes.digests8_correct
#check_spec_boundary rind.x86_64.keccakLanes.interleave_correct
#check_spec_boundary rind.x86_64.keccakLanes.deinterleave_correct
#check_spec_boundary rind.x86_64.keccakPermute.constant_time
#check_spec_boundary rind.x86_64.keccakPermute.permute_correct
#check_spec_boundary rind.x86_64.keyPowers.key_powers_correct
#check_spec_boundary rind.x86_64.montNohw.bn_mul_mont_nohw_correct
#check_spec_boundary rind.x86_64.mul4x.bn_mul4x_mont_correct
#check_spec_boundary rind.x86_64.mulx4x.bn_mulx4x_mont_correct
#check_spec_boundary rind.x86_64.polyhashad.poly_hash_ad_internal_correct
#check_spec_boundary rind.x86_64.power5.bn_power5_correct
#check_spec_boundary rind.x86_64.powerx5.bn_powerx5_correct
#check_spec_boundary rind.x86_64.sha1.correct
#check_spec_boundary rind.x86_64.sha2asm.correct
#check_spec_boundary rind.x86_64.sha256shaext.constant_time
#check_spec_boundary rind.x86_64.sha256shaext.sha256_compress_blocks_shaext_correct
#check_spec_boundary rind.x86_64.sha256x8.constant_time
#check_spec_boundary rind.x86_64.sha256x8.compress_correct
#check_spec_boundary rind.x86_64.sqr8x.bn_sqr8x_internal_correct
#check_spec_boundary rind.x86_64.sqr8xmont.bn_sqr8x_mont_correct
#check_spec_boundary rind.x86_64.sqrx8x.bn_sqrx8x_internal_correct
#check_spec_boundary rind.x86_64.sqrx8xmont.bn_sqrx8x_mont_correct
#check_spec_boundary rind.x86_64.aes_gcm_seal_avx2
#check_spec_boundary rind.x86_64.aes_gcm_seal_avx512
#check_spec_boundary rind.x86_64.aes_gcm_open_separate_tag_avx512

-- Any memory the HMAC routines leave holds two states.
theorem rind.x86_64.hmac_returns {α} {c : rind.abi.Call VG.X86_64.isa α} :
    rind.x86_64.VgHmacLinked c → ∀ s u, ∃ r, c.output s u r := by
  have state (m p) : ∃ r : rind.x86_64.HmacState, rind.memoryBytes m p 192 = rind.abi.bytes r :=
    (rind.abi.Fixed.onto _ (by simp [rind.memoryBytes])).imp fun _ => Eq.symm
  rintro ⟨⟩ s u <;>
    exact ⟨(_, _), (state u.mem (s.gpr .rdi)).choose_spec, (state u.mem (s.gpr .rsi)).choose_spec⟩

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

-- The Keccak blocks' timing depends on their two pointers, and the AVX2 rounds' on RSP too.
namespace rind.x86_64.keccakLanes
open VG
theorem permute_constant_time : ConstantTime asm.I keccakPermute.Pre keccakPermute.Public
    (registered_program% "rind::low::x86_64::sha3_keccak4x_avx2::permute") := keccakPermute.permute_correct.2.1
theorem permute4_constant_time : ConstantTime asm.I (PermutePre 800) Public
    (registered_program% "rind::low::x86_64::sha3_keccak_lanes::permute4") := permute4_correct.2.1
theorem permute8_constant_time : ConstantTime asm.I (PermutePre 1600) Public
    (registered_program% "rind::low::x86_64::sha3_keccak_lanes::permute8") := permute8_correct.2.1
theorem absorb8_constant_time : ConstantTime asm.I (PermutePre 1088) Public
    (registered_program% "rind::low::x86_64::sha3_keccak_lanes::absorb8") := absorb8_correct.2.1
theorem digests4_constant_time : ConstantTime asm.I (Pre 800 128) Public
    (registered_program% "rind::low::x86_64::sha3_keccak_lanes::digests4") := digests4_correct.2.1
theorem digests8_constant_time : ConstantTime asm.I (Pre 1088 256) Public
    (registered_program% "rind::low::x86_64::sha3_keccak_lanes::digests8") := digests8_correct.2.1
theorem interleave_constant_time : ConstantTime asm.I (Pre 1600 1600) Public
    (registered_program% "rind::low::x86_64::sha3_keccak_lanes::interleave") := interleave_correct.2.1
theorem deinterleave_constant_time : ConstantTime asm.I (Pre 1600 1600) Public
    (registered_program% "rind::low::x86_64::sha3_keccak_lanes::deinterleave") := deinterleave_correct.2.1
end rind.x86_64.keccakLanes

-- The mixed additions' and the eight-way SHA-256 rounds' timing depends on their pointers and
-- RSP, and SHA-1's on its block count too.
namespace rind.x86_64.mixAdd
open VG
theorem p256_constant_time : ConstantTime asm.I (Pre false) pub
    (registered_program% "rind::low::x86_64::p256_montjmixadd::p256_montjmixadd") := p256_correct.2.1
theorem p256_alt_constant_time : ConstantTime asm.I (Pre false) pub
    (registered_program% "rind::low::x86_64::p256_montjmixadd_alt::p256_montjmixadd_alt") := p256_alt_correct.2.1
theorem p384_constant_time : ConstantTime asm.I (Pre true) pub
    (registered_program% "rind::low::x86_64::p384_montjmixadd::p384_montjmixadd") := p384_correct.2.1
theorem p384_alt_constant_time : ConstantTime asm.I (Pre true) pub
    (registered_program% "rind::low::x86_64::p384_montjmixadd_alt::p384_montjmixadd_alt") := p384_alt_correct.2.1
end rind.x86_64.mixAdd
theorem rind.x86_64.sha256x8.compress_constant_time : VG.ConstantTime asm.I Pre Public
    (registered_program% "rind::low::x86_64::sha256x8::compress") := compress_correct.2.1

-- The Montgomery products' timing depends on their pointers, width and RSP, and the powers' on `INC`'s address too.
namespace rind.x86_64.montCall
open VG
theorem nohw_constant_time : ConstantTime asm.I montNohw.Pre mul4x.Pub
    (registered_program% "rind::low::x86_64::mont::bn_mul_mont_nohw") := montNohw.bn_mul_mont_nohw_correct.2.1
theorem mul4x_constant_time : ConstantTime asm.I mul4x.Pre mul4x.Pub
    (registered_program% "rind::low::x86_64::mont::bn_mul4x_mont") := mul4x.bn_mul4x_mont_correct.2.1
theorem mulx4x_constant_time : ConstantTime asm.I mulx4x.Pre mulx4x.Pub
    (registered_program% "rind::low::x86_64::mont::bn_mulx4x_mont") := mulx4x.bn_mulx4x_mont_correct.2.1
theorem sqr8x_constant_time : ConstantTime asm.I sqr8xmont.Pre8 sqrx8xmont.Pub
    (registered_program% "rind::low::x86_64::mont::bn_sqr8x_mont") := sqr8xmont.bn_sqr8x_mont_correct.2.1
theorem sqrx8x_constant_time : ConstantTime asm.I sqrx8xmont.Pre sqrx8xmont.Pub
    (registered_program% "rind::low::x86_64::mont::bn_sqrx8x_mont") := sqrx8xmont.bn_sqrx8x_mont_correct.2.1
theorem power5_constant_time : ConstantTime asm.I power5.Pre powerx5.Pub
    (registered_program% "rind::low::x86_64::mont_exp::bn_power5") := power5.bn_power5_correct.2.1
theorem powerx5_constant_time : ConstantTime asm.I powerx5.Pre powerx5.Pub
    (registered_program% "rind::low::x86_64::mont_exp::bn_powerx5") := powerx5.bn_powerx5_correct.2.1
end rind.x86_64.montCall

-- GHASH's timing depends on its operands' registers and its two statics' addresses,
-- and the Argon2 compression's on its pointers, mode and RSP.
theorem rind.x86_64.ssse3.ghash_constant_time : VG.ConstantTime asm.I (fun _ => True)
    (taint.Agree [Rind.X86_64.GhashSsse3.reverseName, Rind.X86_64.GhashSsse3.maskName]
      (taint.entry [.rdi, .rsi, .rdx, .rcx]))
    (registered_program% "rind::low::x86_64::ghash_ssse3_x86_64::gcm_ghash_ssse3") := ghash_ct
theorem rind.x86_64.argon2avx512asm.compress_constant_time : VG.ConstantTime asm.I (fun _ => True) Public
    (registered_program% "rind::low::x86_64::argon2_avx512::compress_avx512_asm") := constant_time

-- Comparing 16 bytes, all in registers, has one trace.
theorem rind.x86_64.compare.ct_compare_16_constant_time : VG.ConstantTime asm.I FixedPre (fun _ _ => True)
    (registered_program% "rind::low::x86_64::cpu::ct_compare_16") := ct_compare_16_correct.2.1

-- Kraken's calls and blocks name the release's code, which `binds` holds to the text of the proof.
def rind.x86_64.kraken.Timed (code : List kraken.Line) (Pre : Rind.X86_64.State → Prop)
    (Pub : Rind.X86_64.State → Rind.X86_64.State → Prop) : Prop :=
  ∃ N prog, Rind.X86_64.Ground.binds N prog code = true ∧ Rind.X86_64.Ground.ObliviousCall N prog Pre Pub
theorem rind.x86_64.sha1.nohw_timed : kraken.Timed kraken.Sha1Nohw.code Pre Pub :=
  ⟨_, _, nohw_binds, Rind.X86_64.Ground.sha1_block_data_order_nohw_oblivious⟩
theorem rind.x86_64.sha2asm.sha256_nohw_timed :
    kraken.Timed kraken.Sha256Nohw.code (Pre .scalar256) (Pub .scalar256) :=
  ⟨_, _, sha256_binds, Rind.X86_64.Ground.sha256_block_data_order_nohw_oblivious⟩
theorem rind.x86_64.sha2asm.sha512_nohw_timed :
    kraken.Timed kraken.Sha512Nohw.code (Pre .scalar512) (Pub .scalar512) :=
  ⟨_, _, sha512_binds, Rind.X86_64.Ground.sha512_block_data_order_nohw_oblivious⟩
def rind.x86_64.kraken.Block.Timed (code : List kraken.Line) (Pre : Rind.X86_64.State → Prop)
    (Pub : Rind.X86_64.State → Rind.X86_64.State → Prop) : Prop :=
  ∃ N prog, Rind.X86_64.Ground.bindsBlock N prog code = true ∧ Rind.X86_64.Ground.Oblivious N prog Pre Pub
-- The SHA extensions' compression's timing depends on its pointers and block count.
theorem rind.x86_64.sha256shaext.compress_blocks_timed : kraken.Block.Timed kraken.Sha256Shaext.code Pre Pub :=
  ⟨_, _, compress_binds, Rind.X86_64.Ground.sha256_compress_blocks_shaext_oblivious⟩

-- GHASH's timing depends on its three pointers and how many blocks it hashes.
open rind.x86_64.hashBlocks in
theorem rind.x86_64.hashBlocks.hash_blocks_constant_time : VG.ConstantTime asm.I (fun s => ∃ n, Pre n s) Public
    (registered_program% "rind::low::x86_64::ghash::hash_blocks") :=
  fun _ _ _ _ _ _ ⟨n, h₁⟩ ⟨m, h₂⟩ hp => by
    have same := congrArg BitVec.toNat (h₁.len.symm.trans (hp.2.2.2.trans h₂.len))
    have small₁ := h₁.small
    have small₂ := h₂.small
    simp only [BitVec.toNat_ofNat] at same
    obtain rfl : n = m := by omega
    exact (hash_blocks_correct h₁.pos small₁).2.1 _ _ _ _ _ _ h₁ h₂ hp

-- The key's powers' timing depends on the table's pointer alone.
theorem rind.x86_64.keyPowers.key_powers_constant_time : VG.ConstantTime asm.I Pre Public
    (registered_program% "rind::low::x86_64::ghash::key_powers") := key_powers_correct.2.1

open rind.x86_64 point keccakLanes in
run_cmd
  Lean.Elab.Command.liftTermElabM <| rind.checkTimed `Rind.X86_64.Generated.AssemblyLinked
    [(``sysv.CallDesc.call, ``VG.ConstantTime, 3), (``sysv.CallDesc.usize, ``VG.ConstantTime, 3),
      (``kraken.Call.mk, ``kraken.Timed, 0), (``kraken.Block.mk, ``kraken.Block.Timed, 0)]
    [``Rind.X86_64.CopyRow.constantTime, ``l1_constant_time, ``l4_constant_time, ``l5_constant_time, ``l7_constant_time,
      ``permute_constant_time, ``permute4_constant_time, ``permute8_constant_time, ``absorb8_constant_time,
      ``digests4_constant_time, ``digests8_constant_time, ``interleave_constant_time, ``deinterleave_constant_time,
      ``mixAdd.p256_constant_time, ``mixAdd.p256_alt_constant_time, ``mixAdd.p384_constant_time,
      ``mixAdd.p384_alt_constant_time, ``sha256x8.compress_constant_time,
      ``hashBlocks.hash_blocks_constant_time, ``keyPowers.key_powers_constant_time,
      ``compare.ct_compare_16_constant_time, ``ssse3.ghash_constant_time, ``argon2avx512asm.compress_constant_time,
      ``montCall.nohw_constant_time, ``montCall.mul4x_constant_time, ``montCall.mulx4x_constant_time,
      ``montCall.sqr8x_constant_time, ``montCall.sqrx8x_constant_time, ``montCall.power5_constant_time,
      ``montCall.powerx5_constant_time, ``sha1.nohw_timed, ``sha2asm.sha256_nohw_timed, ``sha2asm.sha512_nohw_timed,
      ``sha256shaext.compress_blocks_timed]

-- An axiom pin alone cannot detect extra constructors hidden in its type.
-- Check a binding from each other kind of family.
open rind.x86_64 in
run_cmd do
  let deps ← Lean.Elab.Command.liftCoreM <| rind.checkSpecBoundary ``sysv_x86_64_call.mldsa {}
  for other in [``compare16Call, ``chacha20_init_call, ``ghashCall] do
    if deps.contains other then throwError "ML-DSA depends on unrelated binding {other}"
