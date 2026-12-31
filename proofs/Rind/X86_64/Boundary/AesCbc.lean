module
import all Rind.X86_64.Abi.VaesCbc
import all Rind.X86_64.AesCbcVaesAsm
import Rind.X86_64.AesHwCbcEnc
import Rind.X86_64.Boundary
import Rind.X86_64.SysVProof

theorem rind.x86_64.vaescbc_possible {α} {c : rind.abi.Call rind.x86_64.asm.I α} :
    rind.x86_64.VaesCbcLinked c → rind.abi.Possible c := by
  rintro ⟨⟩ <;> exact rind.x86_64.sysv.callWith_possible.imp (Exists.imp fun _ s => ⟨s, trivial⟩) fun h s u _ _ => h s u

theorem rind.x86_64.aescbcvaesasm.constant_time_registered :
    VG.ConstantTime rind.x86_64.asm.I (fun _ => True) Pub
      (registered_program% "rind::low::x86_64::aes_cbc::aes_cbc_decrypt_vaes") :=
  constant_time

#check_spec_boundary rind.x86_64.sysv_x86_64_call.vaescbc using rind.x86_64.vaescbc_possible
  timed [rind.x86_64.aescbcvaesasm.constant_time_registered]
#check_spec_boundary rind.x86_64.aescbcvaesasm.constant_time
#check_spec_boundary rind.x86_64.aeshwcbc.encLoop_run
#check_spec_boundary rind.x86_64.aeshwcbc.encLoop_constant_time
