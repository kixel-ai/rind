module
import all Rind.X86_64.Abi.MixAdd
import Rind.X86_64.Boundary
import all Rind.X86_64.MixAddProof
import Rind.X86_64.SysVProof

theorem rind.x86_64.mixadd_possible {α} {c : rind.abi.Call rind.x86_64.asm.I α} :
    rind.x86_64.MixAddLinked c → rind.abi.Possible c := by
  rintro ⟨⟩ <;> exact (rind.x86_64.sysv.possible _).imp (Exists.imp fun _ s => ⟨s, trivial⟩) fun h s u _ _ => h s u

-- The mixed additions' timing depends on their pointers and RSP.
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

#check_spec_boundary rind.x86_64.sysv_x86_64_call.mixadd using rind.x86_64.mixadd_possible
  timed [rind.x86_64.mixAdd.p256_constant_time, rind.x86_64.mixAdd.p256_alt_constant_time,
    rind.x86_64.mixAdd.p384_constant_time, rind.x86_64.mixAdd.p384_alt_constant_time]
