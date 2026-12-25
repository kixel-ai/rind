module
import Rind.CallBoundary
import Rind.X86_64.SysVProof
import VerifiedGarbage.Proof.Framework.Contract
import all Rind.X86_64.Abi
import all Rind.X86_64.AesCbcVaesAsm
import all Rind.X86_64.AesCtr
import all Rind.X86_64.AesGcmAvx2Asm
import all Rind.X86_64.AesGcmAvx2Update
import all Rind.X86_64.AesGcmAvx512Asm
import all Rind.X86_64.AesGcmAvx512Update
import all Rind.X86_64.AesNi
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
import all Rind.X86_64.MixAddProof
import all Rind.X86_64.MlDsaPointAsm
import all Rind.X86_64.MontNohwProof
import all Rind.X86_64.Mul4xProof
import all Rind.X86_64.Mulx4xProof
import all Rind.X86_64.PolyHashAdProof
import all Rind.X86_64.Sha1Proof
import all Rind.X86_64.Sha256x8Ct
import all Rind.X86_64.Sha256x8Proof
import all Rind.X86_64.Sha2Proof
import all Rind.X86_64.Sqr8xInternal
import all Rind.X86_64.Sqrx8xInternal
import all Rind.X86_64.VaesApi

-- Each calling rule names the theorem that its calls are possible, or has a
-- line in `Rind.CallBoundary`'s `exemptions`.
instance : rind.abi.Represents _ (VG.Exec rind.x86_64.asm.I) := ⟨fun _ _ => True⟩
instance : rind.abi.Represents _ (VG.Exec VG.X86_64.isa) := ⟨fun _ _ => True⟩
theorem rind.x86_64.aesni_possible {α} {c : rind.abi.Call rind.x86_64.asm.I α} :
    rind.x86_64.AesNiLinked c → rind.abi.Possible c := by
  rintro ⟨⟩ <;> exact (rind.x86_64.sysv.possible _).imp (Exists.imp fun _ s => ⟨s, trivial⟩) fun h s u _ _ => h s u
theorem rind.x86_64.compare_possible {α} {c : rind.abi.Call rind.x86_64.asm.I α} :
    rind.x86_64.CompareLinked c → rind.abi.Possible c := by
  rintro ⟨⟩; exact (rind.x86_64.sysv.usize_possible).imp (Exists.imp fun _ s => ⟨s, trivial⟩) fun h s u _ _ => h s u
theorem rind.x86_64.copyRow_possible {α} {c : rind.abi.Call rind.x86_64.asm.I α} :
    rind.x86_64.CopyRowLinked c → rind.abi.Possible c := by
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
theorem rind.x86_64.sha1_possible {α} {c : rind.abi.Call rind.x86_64.asm.I α} :
    rind.x86_64.Sha1Linked c → rind.abi.Possible c := by
  rintro ⟨⟩; exact (rind.x86_64.sysv.possible _).imp (Exists.imp fun _ s => ⟨s, trivial⟩) fun h s u _ _ => h s u
theorem rind.x86_64.sha256x8_possible {α} {c : rind.abi.Call rind.x86_64.asm.I α} :
    rind.x86_64.Sha256x8Linked c → rind.abi.Possible c := by
  rintro ⟨⟩; exact (rind.x86_64.sysv.possible _).imp (Exists.imp fun _ s => ⟨s, trivial⟩) fun h s u _ _ => h s u

-- A key at 4096, its schedule at 8192 and the stack at 16384. The routine's
-- contract asks nothing else, and any 240 bytes are 15 round keys.
theorem rind.x86_64.vgaeskey_possible {α} {c : rind.abi.Call VG.X86_64.isa α} :
    rind.x86_64.VgAesKeyLinked c → rind.abi.Possible c := by
  rintro ⟨schedule, key, t, hk⟩
  refine ⟨⟨{ gpr := fun r => match r with
               | .rdi => 4096 | .rsi => BitVec.ofNat 64 key.length | .rdx => 8192 | .rsp => 16384 | _ => 0
             cf := none, zf := none, sf := none, of := none
             mem := fun a => ((key.val.map (·.bv))[(a - 4096).toNat]?).getD 0
             rd := [⟨4096, key.length⟩], wr := [⟨8192, 240⟩] }, ⟨?_, ?_, ?_⟩, trivial⟩, fun s u _ _ => ?_⟩
  · rcases hk with hk | hk | hk <;> simp only [hk] <;>
      (sig_reduce [rind.leakage.aesExpandKeyContract, rind.leakage.inputs, rind.leakage.aesExpandKeySig,
        VG.X86_64.abi, VG.X86_64.argRegs]
       sig_and_intros
       all_goals first
         | trivial
         | (refine .cons (fun b hb _ => ?_) (.cons (fun _ h => nomatch h) .nil)
            obtain rfl := List.mem_singleton.mp hb
            exact VG.Region.disjoint_of_le (by decide +kernel) (by decide +kernel) (by decide +kernel))
         | (intro r hr a ha
            obtain rfl := List.mem_singleton.mp hr
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl <;>
              exact VG.Region.disjoint_of_le (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  · rcases hk with hk | hk | hk <;> simp [hk]
  · refine List.ext_getElem (by simp [rind.memoryBytes]) fun i h1 h2 => ?_
    have small : i < key.length := by simpa using h2
    have here : (4096#64 + BitVec.ofNat 64 i - 4096#64).toNat = i := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega
    simp only [rind.memoryBytes, List.getElem_map, List.getElem_range]
    change ((key.val.map (·.bv))[(4096#64 + BitVec.ofNat 64 i - 4096#64).toNat]?).getD 0 = _
    rw [here, List.getElem?_eq_getElem (by simpa using small)]
    simp
  · exact (rind.abi.Fixed.onto _ (by simp [rind.memoryBytes])).imp fun _ => Eq.symm

-- Standalone assembly contracts pinned outside the Rust witness inventories.
#check_spec_boundary rind.x86_64.sysv_x86_64_call.aesni using rind.x86_64.aesni_possible
#check_spec_boundary rind.x86_64.sysv_x86_64_call.affine
#check_spec_boundary rind.x86_64.sysv_x86_64_call.chacha20
#check_spec_boundary rind.x86_64.sysv_x86_64_call.chacha20poly1305
#check_spec_boundary rind.x86_64.sysv_x86_64_call.compare using rind.x86_64.compare_possible
#check_spec_boundary rind.x86_64.sysv_x86_64_call.ghashclmul using rind.x86_64.ghashclmul_possible
#check_spec_boundary rind.x86_64.sysv_x86_64_call.keccak using rind.x86_64.keccak_possible
#check_spec_boundary rind.x86_64.sysv_x86_64_call.mixadd using rind.x86_64.mixadd_possible
#check_spec_boundary rind.x86_64.sysv_x86_64_call.mldsa using rind.x86_64.mldsa_possible
#check_spec_boundary rind.x86_64.sysv_x86_64_call.rsamont
#check_spec_boundary rind.x86_64.sysv_x86_64_call.sha1 using rind.x86_64.sha1_possible
#check_spec_boundary rind.x86_64.sysv_x86_64_call.sha256x8 using rind.x86_64.sha256x8_possible
#check_spec_boundary rind.x86_64.sysv_x86_64_call.vgaeskey using rind.x86_64.vgaeskey_possible
#check_spec_boundary rind.x86_64.sysv_x86_64_call.vgchacha20
#check_spec_boundary rind.x86_64.sysv_x86_64_call.vgchacha20poly1305
#check_spec_boundary rind.x86_64.sysv_x86_64_call.vgpoly1305
#check_spec_boundary rind.x86_64.sysv_x86_64_call.vghmac
#check_spec_boundary rind.x86_64.sysv_x86_64_call.argon2
#check_spec_boundary rind.x86_64.sysv_x86_64_call.copyrow using rind.x86_64.copyRow_possible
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
#check_spec_boundary rind.x86_64.aesCtr.ctr_correct
#check_spec_boundary rind.x86_64.aesNi.encrypt_correct
#check_spec_boundary rind.x86_64.aesNi.decrypt_correct
#check_spec_boundary rind.x86_64.aesNi.invert_correct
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
#check_spec_boundary rind.x86_64.sha1.correct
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

-- The mixed additions' and the SHA-256 rounds' timing depends on their pointers and RSP,
-- and SHA-1's on the block count too.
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
theorem rind.x86_64.sha1.nohw_constant_time : VG.ConstantTime asm.I Pre Pub
    (registered_program% "rind::low::x86_64::sha1::sha1_block_data_order_nohw") := correct.2.1
theorem rind.x86_64.sha256x8.compress_constant_time : VG.ConstantTime asm.I Pre Public
    (registered_program% "rind::low::x86_64::sha256x8::compress") := compress_correct.2.1

-- Comparing 16 bytes, all in registers, has one trace.
theorem rind.x86_64.compare.ct_compare_16_constant_time : VG.ConstantTime asm.I FixedPre (fun _ _ => True)
    (registered_program% "rind::low::x86_64::cpu::ct_compare_16") := ct_compare_16_correct.2.1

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

-- AES-NI's blocks' timing depends on their two pointers alone.
namespace rind.x86_64.aesNi
open VG
theorem encrypt128_constant_time : ConstantTime asm.I (Pre 10) Public
    (registered_program% "rind::low::x86_64::aes::aes128_encrypt") := (encrypt_correct (.inl rfl)).2.1
theorem decrypt128_constant_time : ConstantTime asm.I (Pre 10) Public
    (registered_program% "rind::low::x86_64::aes::aes128_decrypt") := (decrypt_correct (.inl rfl)).2.1
theorem invert128_constant_time : ConstantTime asm.I (InvertPre 10) InvertPublic
    (registered_program% "rind::low::x86_64::aes::aes128_invert") := (invert_correct (.inl rfl)).2.1
theorem encrypt192_constant_time : ConstantTime asm.I (Pre 12) Public
    (registered_program% "rind::low::x86_64::aes::aes192_encrypt") := (encrypt_correct (.inr (.inl rfl))).2.1
theorem decrypt192_constant_time : ConstantTime asm.I (Pre 12) Public
    (registered_program% "rind::low::x86_64::aes::aes192_decrypt") := (decrypt_correct (.inr (.inl rfl))).2.1
theorem invert192_constant_time : ConstantTime asm.I (InvertPre 12) InvertPublic
    (registered_program% "rind::low::x86_64::aes::aes192_invert") := (invert_correct (.inr (.inl rfl))).2.1
theorem encrypt256_constant_time : ConstantTime asm.I (Pre 14) Public
    (registered_program% "rind::low::x86_64::aes::aes256_encrypt") := (encrypt_correct (.inr (.inr rfl))).2.1
theorem decrypt256_constant_time : ConstantTime asm.I (Pre 14) Public
    (registered_program% "rind::low::x86_64::aes::aes256_decrypt") := (decrypt_correct (.inr (.inr rfl))).2.1
theorem invert256_constant_time : ConstantTime asm.I (InvertPre 14) InvertPublic
    (registered_program% "rind::low::x86_64::aes::aes256_invert") := (invert_correct (.inr (.inr rfl))).2.1
end rind.x86_64.aesNi

-- AES-NI's counter mode's timing depends on its two pointers and the number of rounds.
namespace rind.x86_64.aesCtr
open VG
open rind.x86_64.aesNi (Rounds)
theorem same_rounds {n r r' : Nat} (hr : Rounds r) (hr' : Rounds r') {s t : asm.S} (h : Pre n r s) (h' : Pre n r' t)
    (hp : Public s t) : r = r' := by
  have same := congrArg BitVec.toNat (h.len.symm.trans (hp.2.2.trans h'.len))
  simp only [BitVec.toNat_ofNat] at same
  unfold Rounds at hr hr'
  omega
theorem ctr5_constant_time : ConstantTime asm.I (fun s => ∃ r, Rounds r ∧ Pre 5 r s) Public
    (registered_program% "rind::low::x86_64::aes_ctr::xor_ctr5") :=
  fun _ _ _ _ _ _ ⟨r, hr, h₁⟩ ⟨r', hr', h₂⟩ hp => by
    obtain rfl := same_rounds hr hr' h₁ h₂ hp
    exact (ctr_correct (.inl rfl) hr).2.1 _ _ _ _ _ _ h₁ h₂ hp
theorem ctr8_constant_time : ConstantTime asm.I (fun s => ∃ r, Rounds r ∧ Pre 8 r s) Public
    (registered_program% "rind::low::x86_64::aes_ctr::xor_ctr8") :=
  fun _ _ _ _ _ _ ⟨r, hr, h₁⟩ ⟨r', hr', h₂⟩ hp => by
    obtain rfl := same_rounds hr hr' h₁ h₂ hp
    exact (ctr_correct (.inr rfl) hr).2.1 _ _ _ _ _ _ h₁ h₂ hp
end rind.x86_64.aesCtr

open rind.x86_64 point keccakLanes in
run_cmd
  Lean.Elab.Command.liftTermElabM <| rind.checkTimed `Rind.X86_64.Generated.AssemblyLinked
    [(``sysv.CallDesc.call, ``VG.ConstantTime, 3), (``sysv.CallDesc.usize, ``VG.ConstantTime, 3)]
    [``Rind.X86_64.CopyRow.constantTime, ``l1_constant_time, ``l4_constant_time, ``l5_constant_time, ``l7_constant_time,
      ``permute_constant_time, ``permute4_constant_time, ``permute8_constant_time, ``absorb8_constant_time,
      ``digests4_constant_time, ``digests8_constant_time, ``interleave_constant_time, ``deinterleave_constant_time,
      ``mixAdd.p256_constant_time, ``mixAdd.p256_alt_constant_time, ``mixAdd.p384_constant_time,
      ``mixAdd.p384_alt_constant_time, ``sha1.nohw_constant_time, ``sha256x8.compress_constant_time,
      ``hashBlocks.hash_blocks_constant_time, ``keyPowers.key_powers_constant_time,
      ``compare.ct_compare_16_constant_time,
      ``aesNi.encrypt128_constant_time, ``aesNi.decrypt128_constant_time, ``aesNi.invert128_constant_time,
      ``aesNi.encrypt192_constant_time, ``aesNi.decrypt192_constant_time, ``aesNi.invert192_constant_time,
      ``aesNi.encrypt256_constant_time, ``aesNi.decrypt256_constant_time, ``aesNi.invert256_constant_time,
      ``aesCtr.ctr5_constant_time, ``aesCtr.ctr8_constant_time]

-- An axiom pin alone cannot detect extra constructors hidden in its type.
-- Check a binding from each of the three former tables.
open rind.x86_64 in
run_cmd do
  let deps ← Lean.Elab.Command.liftCoreM <| rind.checkSpecBoundary ``sysv_x86_64_call.mldsa {}
  for other in [``compare16Call, ``chacha20_init_call, ``ssse3.invocation] do
    if deps.contains other then throwError "ML-DSA depends on unrelated binding {other}"
