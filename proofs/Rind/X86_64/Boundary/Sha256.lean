module
import all Rind.X86_64.Abi.Sha256
import all Rind.X86_64.Abi.Sha256Nohw
import Rind.X86_64.Kraken.Boundary
import all Rind.X86_64.Sha256NohwBridge
import all Rind.X86_64.Sha2Proof
import Rind.X86_64.SysVProof

theorem rind.x86_64.sha256_possible {α} {c : rind.abi.Call rind.x86_64.asm.I α} :
    rind.x86_64.Sha256Linked c → rind.abi.Possible c := by
  rintro ⟨⟩ <;> exact (rind.x86_64.sysv.possible _).imp (Exists.imp fun _ s => ⟨s, trivial⟩) fun h s u _ _ => h s u

theorem rind.x86_64.sha256_nohw_possible {α} [rind.abi.Layout α] {c : rind.x86_64.kraken.Call α} :
    rind.x86_64.Sha256NohwLinked c → rind.x86_64.kraken.Possible c := by
  have ok : Rind.X86_64.Ground.links "K256" rind.x86_64.kraken.Sha256Nohw.code = true := by decide +kernel
  rintro ⟨⟩; exact Rind.X86_64.Ground.possible "K256" (by simp [rind.x86_64.sha256NohwCall]) ok

-- SHA-256's timing depends on its pointers, the block count, `K256`'s address and RSP.
namespace rind.x86_64.sha2asm
open VG
theorem sha256_avx_constant_time : ConstantTime asm.I (Pre .avx) (Pub .avx)
    (registered_program% "rind::low::x86_64::sha256::sha256_block_data_order_avx") := (correct .avx).2.1
theorem sha256_ssse3_constant_time : ConstantTime asm.I (Pre .ssse3) (Pub .ssse3)
    (registered_program% "rind::low::x86_64::sha256::sha256_block_data_order_ssse3") := (correct .ssse3).2.1
theorem sha256_nohw_timed : kraken.Timed kraken.Sha256Nohw.code (Pre .scalar256) (Pub .scalar256) :=
  ⟨_, _, sha256_binds, Rind.X86_64.Ground.sha256_block_data_order_nohw_oblivious⟩
end rind.x86_64.sha2asm

#check_spec_boundary rind.x86_64.sysv_x86_64_call.sha256 using rind.x86_64.sha256_possible
  timed [rind.x86_64.sha2asm.sha256_avx_constant_time, rind.x86_64.sha2asm.sha256_ssse3_constant_time]
#check_spec_boundary rind.x86_64.sysv_x86_64_call.sha256nohw using rind.x86_64.sha256_nohw_possible
  timed [rind.x86_64.sha2asm.sha256_nohw_timed]
#check_spec_boundary rind.x86_64.sha2asm.correct
