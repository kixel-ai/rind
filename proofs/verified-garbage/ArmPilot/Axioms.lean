module
import ArmPilot.Pilot
import ArmPilot.Witness
import ArmPilot.Examples

/--
info: 'ArmPilot.pilot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 _private.ArmPilot.Encode.0.ArmPilot.add_word._native.bv_decide.ax_1_82,
 _private.ArmPilot.Encode.0.ArmPilot.add_word._native.bv_decide.ax_1_88,
 _private.ArmPilot.Encode.0.ArmPilot.aese_word._native.bv_decide.ax_1_172,
 _private.ArmPilot.Encode.0.ArmPilot.ldr_word._native.bv_decide.ax_1_81,
 _private.ArmPilot.Encode.0.ArmPilot.ldr_word._native.bv_decide.ax_1_87,
 _private.ArmPilot.Encode.0.ArmPilot.subs_word._native.bv_decide.ax_1_82,
 _private.ArmPilot.Encode.0.ArmPilot.subs_word._native.bv_decide.ax_1_88,
 _private.ArmPilot.Encode.0.ArmPilot.xar_word._native.bv_decide.ax_1_177,
 _private.ArmPilot.Vector.0.ArmPilot.low_lanes._native.bv_decide.ax_1_9,
 _private.ArmPilot.Vector.0.ArmPilot.sub_bytes._native.bv_decide.ax_1_10]
-/
#guard_msgs in
#print axioms ArmPilot.pilot

/-- info: 'ArmPilot.succeeds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArmPilot.succeeds
