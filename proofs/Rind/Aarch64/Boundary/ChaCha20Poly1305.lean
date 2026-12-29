module
-- `#check_spec_boundary` reads the ArmPilot lift's `bv_decide` certificates in these modules.
import all ArmPilot.Bignum
import all ArmPilot.Carry
import all ArmPilot.Copy
import all ArmPilot.CopyWords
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
import Rind.Aarch64.Aapcs64ResultProof
import all Rind.Aarch64.Abi.ChaCha20Poly1305
import Rind.Aarch64.Boundary
import all Rind.Aarch64.ChaCha20Poly1305Asm
import all Rind.Aarch64.ChaCha20Poly1305Open
import all Rind.Aarch64.ChaCha20Poly1305Sail
import all Rind.Aarch64.ChaCha20Poly1305Seal

theorem rind.aarch64.chacha20poly1305_possible {α} {c : rind.aarch64.aapcs64.Call α}
    (h : rind.aarch64.ChaCha20Poly1305Linked c) : rind.abi.Possible c := by
  cases h <;> exact rind.aarch64.aapcs64.CallDesc.possible_with

namespace rind.aarch64.chacha20poly1305asm
open aapcs64

private theorem pub_of {s u a b} (rel : ArmPilot.RindRelated s a) (rel' : ArmPilot.RindRelated u b)
    (syms : s.vg.syms = u.vg.syms) (same : Public [0, 1, 2, 3, 4, 5] a b) : Pub s u :=
  ⟨same.gpr rel rel', same.gpr rel rel', same.gpr rel rel', same.gpr rel rel',
    same.gpr rel rel', same.gpr rel rel', same.sp rel rel', congrFun syms _⟩

theorem seal_timed : release.chacha20poly1305.chacha20_poly1305_seal.ConstantTime
    (Described Pre) (Public [0, 1, 2, 3, 4, 5]) :=
  constant_time seal_sail.2.1 seal_released pub_of

theorem open_timed : release.chacha20poly1305.chacha20_poly1305_open.ConstantTime
    (Described Pre) (Public [0, 1, 2, 3, 4, 5]) :=
  constant_time open_sail.2.1 open_released pub_of

end rind.aarch64.chacha20poly1305asm

#check_spec_boundary rind.aarch64.aapcs64_call.chacha20poly1305 using rind.aarch64.chacha20poly1305_possible
  timed [rind.aarch64.chacha20poly1305asm.seal_timed, rind.aarch64.chacha20poly1305asm.open_timed]
#check_spec_boundary rind.aarch64.chacha20poly1305asm.seal_constant_time
#check_spec_boundary rind.aarch64.chacha20poly1305asm.open_constant_time
#check_spec_boundary rind.aarch64.chacha20poly1305asm.open_correct
#check_spec_boundary rind.aarch64.chacha20poly1305asm.seal_correct
#check_spec_boundary rind.aarch64.chacha20poly1305asm.open_sail
#check_spec_boundary rind.aarch64.chacha20poly1305asm.seal_sail
