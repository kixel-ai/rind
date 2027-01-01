module
import all Rind.X86_64.Abi.AesNi
import all Rind.X86_64.Abi.Ghash
import all Rind.X86_64.Abi.GhashClmul
import all Rind.X86_64.Abi.VaesInit
import all Rind.X86_64.Abi.VaesUpdate
import all Rind.X86_64.AesCtr
import all Rind.X86_64.AesGcmAvx2Asm
import all Rind.X86_64.AesGcmAvx2Update
import all Rind.X86_64.AesGcmAvx512Asm
import all Rind.X86_64.AesGcmAvx512Hash
import all Rind.X86_64.AesGcmAvx512Update
import Rind.X86_64.Boundary
import all Rind.X86_64.GcmInitAvx2
import all Rind.X86_64.GcmInitAvx512
import all Rind.X86_64.HashBlocks
import all Rind.X86_64.KeyPowers
import all Rind.X86_64.Ssse3Ct
import all Rind.X86_64.StoreBlock
import Rind.X86_64.SysVProof
import all Rind.X86_64.VaesApi

theorem rind.x86_64.aesni_possible {α} {c : rind.abi.Call rind.x86_64.asm.I α} :
    rind.x86_64.AesNiLinked c → rind.abi.Possible c := by
  rintro ⟨⟩ <;> exact (rind.x86_64.sysv.possible _).imp (Exists.imp fun _ s => ⟨s, trivial⟩) fun h s u _ _ => h s u

-- Key expansion, block ciphers and inverse schedules expose only the two pointers.
namespace rind.x86_64.aesNi
open VG
theorem aes128_expand_constant_time : ConstantTime asm.I (ExpandPre .AES_128) Public
    (registered_program% "rind::low::x86_64::aes::aes128_expand") :=
  (expand_correct .AES_128).2.1
theorem aes128_encrypt_constant_time : ConstantTime asm.I (EncryptPre 10) EncryptPublic
    (registered_program% "rind::low::x86_64::aes::aes128_encrypt_asm") :=
  (encrypt_correct (n := 10) (.inl rfl)).2.1
theorem aes128_encrypt_words_constant_time : ConstantTime asm.I (Pre 10) Public
    (registered_program% "rind::low::x86_64::aes::aes128_encrypt_words_asm") :=
  (encrypt_words_correct (n := 10) (.inl rfl)).2.1
theorem aes128_decrypt_constant_time : ConstantTime asm.I (Pre 10) Public
    (registered_program% "rind::low::x86_64::aes::aes128_decrypt") :=
  (decrypt_correct (n := 10) (.inl rfl)).2.1
theorem aes128_invert_constant_time : ConstantTime asm.I (InvertPre 10) InvertPublic
    (registered_program% "rind::low::x86_64::aes::aes128_invert") :=
  (invert_correct (n := 10) (.inl rfl)).2.1
theorem aes192_expand_constant_time : ConstantTime asm.I (ExpandPre .AES_192) Public
    (registered_program% "rind::low::x86_64::aes::aes192_expand") :=
  (expand_correct .AES_192).2.1
theorem aes192_encrypt_constant_time : ConstantTime asm.I (EncryptPre 12) EncryptPublic
    (registered_program% "rind::low::x86_64::aes::aes192_encrypt_asm") :=
  (encrypt_correct (n := 12) (.inr (.inl rfl))).2.1
theorem aes192_encrypt_words_constant_time : ConstantTime asm.I (Pre 12) Public
    (registered_program% "rind::low::x86_64::aes::aes192_encrypt_words_asm") :=
  (encrypt_words_correct (n := 12) (.inr (.inl rfl))).2.1
theorem aes192_decrypt_constant_time : ConstantTime asm.I (Pre 12) Public
    (registered_program% "rind::low::x86_64::aes::aes192_decrypt") :=
  (decrypt_correct (n := 12) (.inr (.inl rfl))).2.1
theorem aes192_invert_constant_time : ConstantTime asm.I (InvertPre 12) InvertPublic
    (registered_program% "rind::low::x86_64::aes::aes192_invert") :=
  (invert_correct (n := 12) (.inr (.inl rfl))).2.1
theorem aes256_expand_constant_time : ConstantTime asm.I (ExpandPre .AES_256) Public
    (registered_program% "rind::low::x86_64::aes::aes256_expand") :=
  (expand_correct .AES_256).2.1
theorem aes256_encrypt_constant_time : ConstantTime asm.I (EncryptPre 14) EncryptPublic
    (registered_program% "rind::low::x86_64::aes::aes256_encrypt_asm") :=
  (encrypt_correct (n := 14) (.inr (.inr rfl))).2.1
theorem aes256_encrypt_words_constant_time : ConstantTime asm.I (Pre 14) Public
    (registered_program% "rind::low::x86_64::aes::aes256_encrypt_words_asm") :=
  (encrypt_words_correct (n := 14) (.inr (.inr rfl))).2.1
theorem aes256_decrypt_constant_time : ConstantTime asm.I (Pre 14) Public
    (registered_program% "rind::low::x86_64::aes::aes256_decrypt") :=
  (decrypt_correct (n := 14) (.inr (.inr rfl))).2.1
theorem aes256_invert_constant_time : ConstantTime asm.I (InvertPre 14) InvertPublic
    (registered_program% "rind::low::x86_64::aes::aes256_invert") :=
  (invert_correct (n := 14) (.inr (.inr rfl))).2.1
end rind.x86_64.aesNi

namespace rind.x86_64.aesCtr
open VG

-- The CTR programs also expose the number of round keys in RCX.
private theorem ctr_constant_time {n : Nat} (hn : n = 3 ∨ n = 5 ∨ n = 8) :
    ConstantTime asm.I (fun s => ∃ r, aesNi.Rounds r ∧ Pre n r s) Public (Rind.X86_64.AesCtr.prog n) := by
  rintro _ _ _ _ _ _ ⟨r, hr, h₁⟩ ⟨q, hq, h₂⟩ hp
  have same := congrArg BitVec.toNat (h₁.len.symm.trans (hp.2.2.trans h₂.len))
  simp only [BitVec.toNat_ofNat] at same
  unfold aesNi.Rounds at hr hq
  obtain rfl : r = q := by omega
  exact (ctr_correct hn hr).2.1 _ _ _ _ _ _ h₁ h₂ hp

theorem xor_ctr3_constant_time : ConstantTime asm.I (fun s => ∃ r, aesNi.Rounds r ∧ Pre 3 r s) Public
    (registered_program% "rind::low::x86_64::aes_ctr::xor_ctr3") :=
  ctr_constant_time (n := 3) (by decide)
theorem xor_ctr5_constant_time : ConstantTime asm.I (fun s => ∃ r, aesNi.Rounds r ∧ Pre 5 r s) Public
    (registered_program% "rind::low::x86_64::aes_ctr::xor_ctr5") :=
  ctr_constant_time (n := 5) (by decide)
theorem xor_ctr8_constant_time : ConstantTime asm.I (fun s => ∃ r, aesNi.Rounds r ∧ Pre 8 r s) Public
    (registered_program% "rind::low::x86_64::aes_ctr::xor_ctr8_asm") :=
  ctr_constant_time (n := 8) (by decide)
end rind.x86_64.aesCtr

#check_spec_boundary rind.x86_64.sysv_x86_64_call.aesni using rind.x86_64.aesni_possible
  timed [rind.x86_64.aesNi.aes128_expand_constant_time, rind.x86_64.aesNi.aes128_encrypt_constant_time,
    rind.x86_64.aesNi.aes128_encrypt_words_constant_time,
    rind.x86_64.aesNi.aes128_decrypt_constant_time, rind.x86_64.aesNi.aes128_invert_constant_time,
    rind.x86_64.aesNi.aes192_expand_constant_time, rind.x86_64.aesNi.aes192_encrypt_constant_time,
    rind.x86_64.aesNi.aes192_encrypt_words_constant_time,
    rind.x86_64.aesNi.aes192_decrypt_constant_time, rind.x86_64.aesNi.aes192_invert_constant_time,
    rind.x86_64.aesNi.aes256_expand_constant_time, rind.x86_64.aesNi.aes256_encrypt_constant_time,
    rind.x86_64.aesNi.aes256_encrypt_words_constant_time,
    rind.x86_64.aesNi.aes256_decrypt_constant_time, rind.x86_64.aesNi.aes256_invert_constant_time,
    rind.x86_64.aesCtr.xor_ctr3_constant_time, rind.x86_64.aesCtr.xor_ctr5_constant_time,
    rind.x86_64.aesCtr.xor_ctr8_constant_time]

theorem rind.x86_64.ghash_possible {α} {c : rind.abi.Call rind.x86_64.asm.I α} :
    rind.x86_64.GhashLinked c → rind.abi.Possible c := by
  rintro ⟨⟩; exact (rind.x86_64.sysv.possible _).imp (Exists.imp fun _ s => ⟨s, trivial⟩) fun h s u _ _ => h s u

theorem rind.x86_64.ssse3.ghash_constant_time : VG.ConstantTime asm.I (fun _ => True)
    (taint.Agree [Rind.X86_64.GhashSsse3.reverseName, Rind.X86_64.GhashSsse3.maskName]
      (taint.entry [.rdi, .rsi, .rdx, .rcx]))
    (registered_program% "rind::low::x86_64::ghash_ssse3_x86_64::gcm_ghash_ssse3") := ghash_ct

#check_spec_boundary rind.x86_64.sysv_x86_64_call.ghash using rind.x86_64.ghash_possible
  timed [rind.x86_64.ssse3.ghash_constant_time]

theorem rind.x86_64.ghashclmul_possible {α} {c : rind.abi.Call rind.x86_64.asm.I α} :
    rind.x86_64.GhashClmulLinked c → rind.abi.Possible c := by
  rintro ⟨⟩ <;> exact (rind.x86_64.sysv.possible _).imp (Exists.imp fun _ s => ⟨s, trivial⟩) fun h s u _ _ => h s u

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

-- The AVX-512 GHASH's timing depends on its three pointers and the block count alone.
theorem rind.x86_64.aesgcmavx512asm.hash_update_constant_time_registered :
    VG.ConstantTime rind.x86_64.asm.I (fun _ => True) HashPublic
      (registered_program% "rind::low::x86_64::aes_gcm_vaes::gcm_hash_update_avx512") :=
  hash_update_constant_time

-- Storing a block's timing depends on the pointer alone, not on the two words.
theorem rind.x86_64.storeBlock.store_block_constant_time_registered : VG.ConstantTime asm.I Pre Pub
    (registered_program% "rind::low::x86_64::ghash::store_block_asm") := store_block_correct.2

#check_spec_boundary rind.x86_64.sysv_x86_64_call.ghashclmul using rind.x86_64.ghashclmul_possible
  timed [rind.x86_64.aesgcmavx512asm.hash_update_constant_time_registered,
    rind.x86_64.storeBlock.store_block_constant_time_registered,
    rind.x86_64.hashBlocks.hash_blocks_constant_time, rind.x86_64.keyPowers.key_powers_constant_time]

theorem rind.x86_64.vaesinit_possible {α} {c : rind.abi.Call rind.x86_64.asm.I α} :
    rind.x86_64.VaesInitLinked c → rind.abi.Possible c := by
  rintro ⟨⟩ <;> exact (rind.x86_64.sysv.possible _).imp (Exists.imp fun _ s => ⟨s, trivial⟩) fun h s u _ _ => h s u

theorem rind.x86_64.gcm_init_avx2.constant_time_registered :
    VG.ConstantTime rind.x86_64.asm.I Pre Pub
      (registered_program% "rind::low::x86_64::aes_gcm_vaes::gcm_init_vpclmulqdq_avx2") :=
  gcm_init_vpclmulqdq_avx2_correct.2.1

theorem rind.x86_64.gcm_init_avx512.constant_time_registered :
    VG.ConstantTime rind.x86_64.asm.I Pre Pub
      (registered_program% "rind::low::x86_64::aes_gcm_vaes::gcm_init_vpclmulqdq_avx512") :=
  gcm_init_vpclmulqdq_avx512_correct.2.1

#check_spec_boundary rind.x86_64.sysv_x86_64_call.vaesinit using rind.x86_64.vaesinit_possible
  timed [rind.x86_64.gcm_init_avx2.constant_time_registered, rind.x86_64.gcm_init_avx512.constant_time_registered]

theorem rind.x86_64.vaesupdate_possible {α} {c : rind.abi.Call rind.x86_64.asm.I α} :
    rind.x86_64.VaesUpdateLinked c → rind.abi.Possible c := by
  rintro ⟨⟩ <;> exact (rind.x86_64.sysv.possible _).imp (Exists.imp fun _ s => ⟨s, trivial⟩) fun h s u _ _ => h s u

theorem rind.x86_64.aesgcmavx2asm.enc_update_constant_time_registered :
    VG.ConstantTime rind.x86_64.asm.I (fun _ => True) Pub
      (registered_program% "rind::low::x86_64::aes_gcm_vaes::aes_gcm_enc_update_vaes_avx2") :=
  enc_update_constant_time

theorem rind.x86_64.aesgcmavx2asm.dec_update_constant_time_registered :
    VG.ConstantTime rind.x86_64.asm.I (fun _ => True) Pub
      (registered_program% "rind::low::x86_64::aes_gcm_vaes::aes_gcm_dec_update_vaes_avx2") :=
  dec_update_constant_time

theorem rind.x86_64.aesgcmavx512asm.enc_update_constant_time_registered :
    VG.ConstantTime rind.x86_64.asm.I (fun _ => True) Pub
      (registered_program% "rind::low::x86_64::aes_gcm_vaes::aes_gcm_enc_update_vaes_avx512") :=
  enc_update_constant_time

theorem rind.x86_64.aesgcmavx512asm.dec_update_constant_time_registered :
    VG.ConstantTime rind.x86_64.asm.I (fun _ => True) Pub
      (registered_program% "rind::low::x86_64::aes_gcm_vaes::aes_gcm_dec_update_vaes_avx512") :=
  dec_update_constant_time

#check_spec_boundary rind.x86_64.sysv_x86_64_call.vaesupdate using rind.x86_64.vaesupdate_possible
  timed [rind.x86_64.aesgcmavx2asm.enc_update_constant_time_registered,
    rind.x86_64.aesgcmavx2asm.dec_update_constant_time_registered,
    rind.x86_64.aesgcmavx512asm.enc_update_constant_time_registered,
    rind.x86_64.aesgcmavx512asm.dec_update_constant_time_registered]

#check_spec_boundary rind.x86_64.aesgcmavx2asm.enc_update_constant_time
#check_spec_boundary rind.x86_64.aesgcmavx2asm.dec_update_constant_time
#check_spec_boundary rind.x86_64.aesgcmavx2asm.update
#check_spec_boundary rind.x86_64.aesgcmavx512asm.enc_update_constant_time
#check_spec_boundary rind.x86_64.aesgcmavx512asm.dec_update_constant_time
#check_spec_boundary rind.x86_64.aesgcmavx512asm.update
#check_spec_boundary rind.x86_64.aesgcmavx512asm.hash_update_constant_time
#check_spec_boundary rind.x86_64.aesgcmavx512asm.hash_update_run
#check_spec_boundary rind.x86_64.aesgcmavx512asm.main_passes
#check_spec_boundary rind.x86_64.aesgcmavx512asm.rest
#check_spec_boundary rind.x86_64.gcm_init_avx2.gcm_init_vpclmulqdq_avx2_correct
#check_spec_boundary rind.x86_64.gcm_init_avx512.gcm_init_vpclmulqdq_avx512_correct
#check_spec_boundary rind.x86_64.hashBlocks.hash_blocks_correct
#check_spec_boundary rind.x86_64.keyPowers.key_powers_correct
#check_spec_boundary rind.x86_64.aes_gcm_seal_avx2
#check_spec_boundary rind.x86_64.aes_gcm_seal_avx512
#check_spec_boundary rind.x86_64.aes_gcm_open_separate_tag_avx512
