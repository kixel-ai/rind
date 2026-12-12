module
public import Rind.Aarch64.Taint
public import RindIsa.AArch64.AesGcm8x192
@[expose] public section

open VG Rind.AArch64 Rind.AArch64.AesGcm8x192 rind.aarch64.taint

/-!
# Constant time of the eight-way AES-192-GCM kernels

The seven arguments in x0–x6 are addresses and a bit count. The check
propagates their agreement and the stack pointer's through the prologue
(in particular to x10 and x11), the loop, all eight tails and the return.
It assumes nothing about the keys, counter, data, tag or initial flags.
-/

namespace rind.aarch64.gcm8x192

/-- Public inputs of the complete kernels, with the stack pointer implicit in `Agree`. -/
def start : Taint := ⟨0x7f, false⟩

private theorem constant_time {p : Prog isa} (h : (check [] p start).isSome = true) :
    ConstantTime isa (fun _ => True) (Agree [] start) p := by
  obtain ⟨_, h⟩ := Option.isSome_iff_exists.mp h
  exact constantTime_of_check h

/-- Any two successful encryptions agreeing on the arguments and SP have the same trace. -/
theorem enc_constant_time : ConstantTime isa (fun _ => True) (Agree [] start) encProg :=
  constant_time (by decide +kernel)

/-- Any two successful decryptions agreeing on the arguments and SP have the same trace. -/
theorem dec_constant_time : ConstantTime isa (fun _ => True) (Agree [] start) decProg :=
  constant_time (by decide +kernel)

end rind.aarch64.gcm8x192

/-- info: 'rind.aarch64.gcm8x192.enc_constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.gcm8x192.enc_constant_time

/-- info: 'rind.aarch64.gcm8x192.dec_constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.gcm8x192.dec_constant_time
