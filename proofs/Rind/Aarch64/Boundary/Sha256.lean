module
import all ArmPilot.Bignum
import all ArmPilot.Carry
import all ArmPilot.Copy
import all ArmPilot.CopyWords
import all ArmPilot.Data
import all ArmPilot.DataWords
import all ArmPilot.Encode
import all ArmPilot.Frame
import all ArmPilot.ImmediateWords
import all ArmPilot.Lanes
import all ArmPilot.Link
import all ArmPilot.Mix
import all ArmPilot.PairWords
import all ArmPilot.Permute
import all ArmPilot.Sha
import all ArmPilot.Shift
import all ArmPilot.Simd
import all ArmPilot.Tables
import all ArmPilot.TransferWords
import all ArmPilot.Vector
import all ArmPilot.VectorWords
import Rind.Aarch64.Aapcs64Proof
import all Rind.Aarch64.Abi
import Rind.Aarch64.Boundary
import all Rind.Aarch64.Sha256HwAsm
import all Rind.Aarch64.Sha256Sail
import all Rind.Aarch64.Sha256ScalarAsm

theorem rind.aarch64.sha256_possible {α} {c : ArmPilot.Routine.SailCall α} :
    rind.aarch64.Sha256Linked c → rind.abi.Possible c := by
  rintro ⟨⟩ <;> exact (rind.aarch64.aapcs64.sail_possible _).imp_right fun h s u _ _ => h s u

namespace rind.aarch64
open VG
-- SHA-256's proofs name K256's address public too, which the loaded image fixes.
theorem sha256.pointers {p Pre} (h : ArmPilot.Routine.SailCT p Pre sha256hw.Pub) :
    ArmPilot.Routine.SailCT p Pre (rind.aarch64.pointers [.x0, .x1, .x2]) :=
  fun loaded pc hs ht ⟨regs, sp⟩ rel rel' syms syms' => h loaded pc hs ht
    ⟨regs _ (by simp), regs _ (by simp), regs _ (by simp), sp, by rw [syms, syms']⟩ rel rel' syms syms'
theorem sha256hw.sail_constant_time : ArmPilot.Routine.SailCT
    (registered_sail_program% "rind::low::aarch64::sha256::sha256_block_data_order_hw") Pre
    (pointers [.x0, .x1, .x2]) := sha256.pointers sha256_block_data_order_hw_sail.2.1
theorem sha256Scalar.sail_constant_time : ArmPilot.Routine.SailCT
    (registered_sail_program% "rind::low::aarch64::sha256::sha256_block_data_order_nohw") Pre
    (pointers [.x0, .x1, .x2]) := sha256.pointers sha256_block_data_order_nohw_sail.2.1
theorem sha256x4.sail_constant_time : ArmPilot.Routine.SailCT
    (registered_sail_program% "rind::low::aarch64::sha256x8::sha256_compress_x4") Pre
    (pointers [.x0, .x1, .x2, .x3, .x4, .x5]) :=
  fun loaded pc hs ht ⟨regs, sp⟩ rel rel' syms syms' => sha256_compress_x4_sail.2.1 loaded pc hs ht
    ⟨regs _ (by simp), regs _ (by simp), regs _ (by simp), regs _ (by simp), regs _ (by simp), regs _ (by simp), sp,
      by rw [syms, syms']⟩ rel rel' syms syms'
end rind.aarch64

#check_spec_boundary rind.aarch64.aapcs64_call.sha256 using rind.aarch64.sha256_possible
  timed [rind.aarch64.sha256Scalar.sail_constant_time, rind.aarch64.sha256hw.sail_constant_time,
    rind.aarch64.sha256x4.sail_constant_time]
#check_spec_boundary rind.aarch64.sha256hw.sha256_block_data_order_hw_correct
#check_spec_boundary rind.aarch64.sha256Scalar.sha256_block_data_order_nohw_correct
#check_spec_boundary rind.aarch64.sha256hw.sha256_block_data_order_hw_sail
#check_spec_boundary rind.aarch64.sha256Scalar.sha256_block_data_order_nohw_sail
#check_spec_boundary rind.aarch64.sha256x4.sha256_compress_x4_sail
