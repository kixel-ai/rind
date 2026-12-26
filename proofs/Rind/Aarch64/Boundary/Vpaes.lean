module
import Rind.Aarch64.Aapcs64Proof
import all Rind.Aarch64.Abi.Vpaes
import Rind.Aarch64.Boundary
import all Rind.Aarch64.VpaesBinding
import all Rind.Aarch64.VpaesBlock
import all Rind.Aarch64.VpaesCallsSail
import all Rind.Aarch64.VpaesCt
import all Rind.Aarch64.VpaesModes
import all Rind.Aarch64.VpaesSetKey
import all Rind.Aarch64.VpaesWitness

theorem rind.aarch64.vpaes.possible {α} {c : ArmPilot.Routine.CallsCall α} (h : rind.aarch64.VpaesLinked c) :
    rind.abi.Possible c := by
  refine ⟨(linked_entry h).imp fun s entry => ⟨entry, ?_⟩, fun s u _ _ => linked_output h s u⟩
  cases h <;> exact ⟨entry.1, entry.2.1, entry.2.2.1⟩

#check_spec_boundary rind.aarch64.aapcs64_call.vpaes using rind.aarch64.vpaes.possible
#check_spec_boundary rind.aarch64.vpaes.block_correct
#check_spec_boundary rind.aarch64.vpaes.setKey_constant_time
#check_spec_boundary rind.aarch64.vpaes.core_constant_time
#check_spec_boundary rind.aarch64.vpaes.encrypt_constant_time
#check_spec_boundary rind.aarch64.vpaes.decrypt_constant_time
#check_spec_boundary rind.aarch64.vpaes.mode_constant_time
#check_spec_boundary rind.aarch64.vpaes.empty_constant_time
#check_spec_boundary rind.aarch64.vpaes.setKey_correct
#check_spec_boundary rind.aarch64.vpaes.ModePre.run
#check_spec_boundary rind.aarch64.vpaes.empty_run
#check_spec_boundary rind.aarch64.vpaes.block_direct
#check_spec_boundary rind.aarch64.vpaes.linked_entry
#check_spec_boundary rind.aarch64.vpaes.linked_output
#check_spec_boundary ArmPilot.Routine.vpaesSetKeyDirect
#check_spec_boundary ArmPilot.Routine.vpaesModeDirect
#check_spec_boundary ArmPilot.Routine.vpaesEmptyDirect
