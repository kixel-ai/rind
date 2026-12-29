module
public import Rind.HaclRfc8439
public import Rind.Aarch64.Aapcs64
public import Rind.Aarch64.Release.VgChaCha20

@[expose] public section

open ArmPilot
open rind.spec.hacl

namespace rind.aarch64.direct

/-!
# Direct ArmPilot boundary for AArch64 ChaCha20

This module deliberately contains the goals for the pilot, rather than
asserting a certificate that has not been replayed. Code.ConstantTime is the
ArmPilot definition over release words. The remaining proof work is to supply
an Image.Runs replay for the two wrappers and a post-state relation to
HaclRfc8439. No VG per-algorithm implementation, specification, or proof
module is imported here.
-/

/-- Release words for the initialization wrapper. -/
def initCode : Code := release.vg.vg_chacha20_init

/-- Release words for the NEON streaming wrapper and its four callees. -/
def applyNeonCode : Code := release.vg.vg_chacha20_apply_neon

@[simp] theorem initCode_release : initCode = release.vg.vg_chacha20_init := rfl
@[simp] theorem applyNeonCode_release : applyNeonCode = release.vg.vg_chacha20_apply_neon := rfl

/-- HACL*'s executable byte model is equal to Rind's RFC 8439 model. -/
theorem applyModel_eq_rfc8439 (key nonce : Bytes) (counter : BitVec 32)
    (input : Bytes) (hk : key.length = 32) (hn : nonce.length = 12) :
    encryptBytes key nonce counter input = rind.spec.chacha20.encrypt key counter nonce input := by
  exact encrypt_eq key nonce counter input hk hn

/-- Public arguments for an initialization replay. Key and nonce bytes remain
unconstrained, while the three object pointers and the aligned stack are held
fixed between the paired runs. -/
def InitPublic (a b : Machine) : Prop :=
  a.x 0 = b.x 0 ∧ a.x 1 = b.x 1 ∧ a.x 2 = b.x 2 ∧ a.sp = b.sp

/-- Public arguments for the streaming wrapper. The buffered-byte count is a
public part of the state, while the key, nonce, keystream, and input bytes may
differ. -/
def ApplyNeonPublic (a b : Machine) : Prop :=
  a.x 0 = b.x 0 ∧ a.x 1 = b.x 1 ∧ a.x 2 = b.x 2 ∧ a.sp = b.sp ∧
  a.mem (a.x 0 + 128) = b.mem (b.x 0 + 128)

/-- The exact constant-time obligation for the initialization words. -/
def initConstantTimeGoal : Prop :=
  initCode.ConstantTime (fun _ => True) InitPublic

/-- The exact constant-time obligation for the streaming words and their
reachable callees. -/
def applyNeonConstantTimeGoal : Prop :=
  applyNeonCode.ConstantTime (fun _ => True) ApplyNeonPublic

/-- The post-state relation that the direct replay must establish for the
initialization wrapper. It is stated as a goal over the ArmPilot machine, so a
future proof cannot discharge it by merely restating a HACL* equality. -/
def initFunctionalGoal : Prop :=
  ∀ im a, initCode.Loaded im a.pc → ∃ pcs x, initCode.Runs ⟨im, a⟩ pcs ⟨im, x⟩

/-- The post-state relation that the direct replay must establish for the
streaming wrapper. Its output relation will be refined to encryptBytes once
the callee replays are proved. -/
def applyNeonFunctionalGoal : Prop :=
  ∀ im a, applyNeonCode.Loaded im a.pc →
    ∃ pcs x, applyNeonCode.Runs ⟨im, a⟩ pcs ⟨im, x⟩

end rind.aarch64.direct
