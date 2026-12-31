module
import all Rind.X86_64.Abi.Affine
import all Rind.X86_64.AffineProof
import all Rind.X86_64.AffineTrace
import Rind.X86_64.Boundary
import Rind.X86_64.SysVProof

theorem rind.x86_64.affine_possible {α} {c : rind.abi.Call rind.x86_64.asm.I α} :
    rind.x86_64.AffineLinked c → rind.abi.Possible c := by
  rintro ⟨⟩ <;> exact (rind.x86_64.sysv.possible _).imp (Exists.imp fun _ s => ⟨s, trivial⟩) fun h s u _ _ => h s u

-- The mixed additions' timing depends on their pointers, the polynomial's address and RSP.
namespace rind.x86_64.affine
open VG
theorem affine_constant_time : ConstantTime asm.I Pre Public
    (registered_program% "rind::low::x86_64::ecp_nistz256::ecp_nistz256_point_add_affine") := affine_correct.2.1
theorem affinex_constant_time : ConstantTime asm.I Pre Public
    (registered_program% "rind::low::x86_64::ecp_nistz256::ecp_nistz256_point_add_affinex") := affinex_correct.2.1
end rind.x86_64.affine

#check_spec_boundary rind.x86_64.sysv_x86_64_call.affine using rind.x86_64.affine_possible
  timed [rind.x86_64.affine.affine_constant_time, rind.x86_64.affine.affinex_constant_time]
#check_spec_boundary rind.x86_64.affine.affine_correct
#check_spec_boundary rind.x86_64.affine.affinex_correct
#check_spec_boundary rind.x86_64.affine.constant_time
