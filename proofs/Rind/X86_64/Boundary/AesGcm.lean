module
import all Rind.X86_64.Abi.Ghash
import all Rind.X86_64.Abi.GhashClmul
import all Rind.X86_64.Abi.VaesInit
import all Rind.X86_64.AesGcmAvx2Asm
import all Rind.X86_64.AesGcmAvx2Update
import all Rind.X86_64.AesGcmAvx512Asm
import all Rind.X86_64.AesGcmAvx512Update
import Rind.X86_64.Boundary
import all Rind.X86_64.GcmInitAvx2
import all Rind.X86_64.GcmInitAvx512
import all Rind.X86_64.HashBlocks
import all Rind.X86_64.KeyPowers
import all Rind.X86_64.Ssse3Ct
import Rind.X86_64.SysVProof
import all Rind.X86_64.VaesApi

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

#check_spec_boundary rind.x86_64.sysv_x86_64_call.ghashclmul using rind.x86_64.ghashclmul_possible
  timed [rind.x86_64.hashBlocks.hash_blocks_constant_time, rind.x86_64.keyPowers.key_powers_constant_time]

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
#check_spec_boundary rind.x86_64.aesgcmavx2asm.enc_update_constant_time
#check_spec_boundary rind.x86_64.aesgcmavx2asm.dec_update_constant_time
#check_spec_boundary rind.x86_64.aesgcmavx2asm.update
#check_spec_boundary rind.x86_64.aesgcmavx512asm.enc_update_constant_time
#check_spec_boundary rind.x86_64.aesgcmavx512asm.dec_update_constant_time
#check_spec_boundary rind.x86_64.aesgcmavx512asm.update
#check_spec_boundary rind.x86_64.aesgcmavx512asm.main_passes
#check_spec_boundary rind.x86_64.aesgcmavx512asm.rest
#check_spec_boundary rind.x86_64.gcm_init_avx2.gcm_init_vpclmulqdq_avx2_correct
#check_spec_boundary rind.x86_64.gcm_init_avx512.gcm_init_vpclmulqdq_avx512_correct
#check_spec_boundary rind.x86_64.hashBlocks.hash_blocks_correct
#check_spec_boundary rind.x86_64.keyPowers.key_powers_correct
#check_spec_boundary rind.x86_64.aes_gcm_seal_avx2
#check_spec_boundary rind.x86_64.aes_gcm_seal_avx512
#check_spec_boundary rind.x86_64.aes_gcm_open_separate_tag_avx512
