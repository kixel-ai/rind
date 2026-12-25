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
import all Rind.Aarch64.AesGcm8x192Asm
import all Rind.Aarch64.AesGcm8x192Kernel
import all Rind.Aarch64.AesGcm8x192Sail
import all Rind.Aarch64.AesGcm8x192Witness
import all Rind.Aarch64.AesGcmShortSail
import Rind.Aarch64.Boundary

theorem rind.aarch64.gcm8x192.possible {α} {c : ArmPilot.Routine.SailCall α} (h : rind.aarch64.AesGcmLinked c) :
    rind.abi.Possible c := ⟨linked_entry h, fun s u _ _ => linked_output h s u⟩

#check_spec_boundary rind.aarch64.aapcs64_call.aesgcm using rind.aarch64.gcm8x192.possible
#check_spec_boundary rind.aarch64.aapcs64_call.aesgcmshort
#check_spec_boundary rind.aarch64.gcm8x192.enc_constant_time
#check_spec_boundary rind.aarch64.gcm8x192.dec_constant_time
#check_spec_boundary rind.aarch64.gcm8x192.enc_correct
#check_spec_boundary rind.aarch64.gcm8x192.dec_correct
#check_spec_boundary rind.aarch64.gcm8x192.sail
#check_spec_boundary rind.aarch64.gcm8x192.linked_entry
#check_spec_boundary rind.aarch64.gcm8x192.linked_output
#check_spec_boundary rind.aarch64.gcmShort.correct
#check_spec_boundary rind.aarch64.gcmShort.constant_time
#check_spec_boundary rind.aarch64.gcmShort.sail
