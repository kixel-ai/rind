module
import all Rind.X86_64.Abi.Vpaes
import Rind.X86_64.Boundary
import Rind.X86_64.SysVProof
import all Rind.X86_64.VpaesCt

theorem rind.x86_64.vpaes_possible {α} {c : rind.abi.Call rind.x86_64.asm.I α} :
    rind.x86_64.VpaesLinked c → rind.abi.Possible c := by
  rintro ⟨⟩
  · exact rind.x86_64.sysv.callWith_possible.imp (Exists.imp fun _ s => ⟨s, trivial⟩) fun h s u _ _ => h s u
  · exact rind.x86_64.sysv.callWith_possible.imp (Exists.imp fun _ s => ⟨s, trivial⟩) fun h s u _ _ => h s u
  all_goals exact (rind.x86_64.sysv.possible _).imp (Exists.imp fun _ s => ⟨s, trivial⟩) fun h s u _ _ => h s u

open Rind.X86_64.Vpaes rind.x86_64.taint in
theorem rind.x86_64.ssse3.set_encrypt_key_constant_time :
    VG.ConstantTime rind.x86_64.asm.I (fun _ => True)
      (Agree [constsName] (taint.entry [.rsp, .rdi, .rsi, .rdx]))
      (registered_program% "rind::low::x86_64::vpaes_x86_64::vpaes_set_encrypt_key") :=
  set_encrypt_key_ct

open Rind.X86_64.Vpaes rind.x86_64.taint in
theorem rind.x86_64.ssse3.set_decrypt_key_constant_time :
    VG.ConstantTime rind.x86_64.asm.I (fun _ => True)
      (Agree [constsName] (taint.entry [.rsp, .rdi, .rsi, .rdx]))
      (registered_program% "rind::low::x86_64::vpaes_x86_64::vpaes_set_decrypt_key") :=
  set_decrypt_key_ct

theorem rind.x86_64.ssse3.encrypt_constant_time :
    VG.ConstantTime rind.x86_64.asm.I (ReadOnly .rdx)
      (Public .rdx [.rsp, .rdi, .rsi, .rdx])
      (registered_program% "rind::low::x86_64::vpaes_x86_64::vpaes_encrypt") :=
  encrypt_ct

theorem rind.x86_64.ssse3.decrypt_constant_time :
    VG.ConstantTime rind.x86_64.asm.I (ReadOnly .rdx)
      (Public .rdx [.rsp, .rdi, .rsi, .rdx])
      (registered_program% "rind::low::x86_64::vpaes_x86_64::vpaes_decrypt") :=
  decrypt_ct

theorem rind.x86_64.ssse3.ctr_constant_time :
    VG.ConstantTime rind.x86_64.asm.I (ReadOnly .rcx)
      (Public .rcx [.rsp, .rdi, .rsi, .rdx, .rcx, .r8])
      (registered_program% "rind::low::x86_64::vpaes_x86_64::vpaes_ctr32_encrypt_blocks") :=
  ctr_ct

theorem rind.x86_64.ssse3.cbc_constant_time :
    VG.ConstantTime rind.x86_64.asm.I (ReadOnly .rcx)
      (Public .rcx [.rsp, .rdi, .rsi, .rdx, .rcx, .r8, .r9])
      (registered_program% "rind::low::x86_64::vpaes_x86_64::vpaes_cbc_encrypt") :=
  cbc_ct

#check_spec_boundary rind.x86_64.sysv_x86_64_call.vpaes using rind.x86_64.vpaes_possible
  timed [rind.x86_64.ssse3.set_encrypt_key_constant_time, rind.x86_64.ssse3.set_decrypt_key_constant_time,
    rind.x86_64.ssse3.encrypt_constant_time, rind.x86_64.ssse3.decrypt_constant_time,
    rind.x86_64.ssse3.ctr_constant_time, rind.x86_64.ssse3.cbc_constant_time]
