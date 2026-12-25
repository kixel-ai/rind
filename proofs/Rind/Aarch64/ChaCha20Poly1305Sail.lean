module
import all ArmPilot.Scope
public import Rind.Aarch64.Dit
public import Rind.Aarch64.ChaCha20Poly1305Open
public import Rind.Aarch64.SailCall
@[expose] public section

/-! # ChaCha20-Poly1305's NEON seal and open on Arm's Sail model, from the loaded words through RET

The buffer, AAD and stack addresses, their lengths, and the constants'
address are public. The key, nonce and every byte are secret, so no fetched
PC or data address depends on them. -/

open ArmPilot.Routine Rind.AArch64.ChaCha20Poly1305
open rind.aarch64.asm (S)
namespace rind.aarch64.chacha20poly1305asm

set_option maxHeartbeats 4000000

private theorem keep_dit {c : VG.Prog Rind.AArch64.isa} (keeps : c.allInstrs dit.keeps = true) {Post : S → S → Prop}
    (h : (∀ s, Pre s → ∃ t u, VG.Exec Rind.AArch64.isa c s t u ∧ Post s u) ∧
      VG.ConstantTime Rind.AArch64.isa Pre Pub c ∧ ∃ s, Pre s) :
    (∀ s, Pre s → ∃ t u, VG.Exec Rind.AArch64.isa c s t u ∧ Post s u ∧ u.vg.dit = s.vg.dit) ∧
      VG.ConstantTime Rind.AArch64.isa Pre Pub c ∧ ∃ s, Pre s :=
  ⟨fun s pre => let ⟨t, u, run, post⟩ := h.1 s pre; ⟨t, u, run, post, dit.kept keeps run⟩, h.2⟩

theorem seal_sail :
    (∀ s, Pre s → ∃ t u, SailRun sealProg s t u ∧ SealPost s u ∧ u.vg.dit = s.vg.dit) ∧
      SailCT sealProg Pre Pub ∧ ∃ s, Pre s :=
  sailFunction (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun _ _ post => post.1.abi.1 .x30 (by decide)) (keep_dit (by decide +kernel) seal_correct)

theorem open_sail :
    (∀ s, Pre s → ∃ t u, SailRun openProg s t u ∧ OpenPost s u ∧ u.vg.dit = s.vg.dit) ∧
      SailCT openProg Pre Pub ∧ ∃ s, Pre s :=
  sailFunction (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun _ _ post => post.1.abi.1 .x30 (by decide)) (keep_dit (by decide +kernel) open_correct)

end rind.aarch64.chacha20poly1305asm
