module
import all ArmPilot.Scope
public import Rind.Aarch64.Aapcs64Proof
public import Rind.Aarch64.ChaCha20Poly1305Open
public import Rind.Aarch64.Dit
public import Rind.Aarch64.Release.ChaCha20Poly1305
public import Rind.Aarch64.SailCall
@[expose] public section

/-! # ChaCha20-Poly1305's NEON seal and open on Arm's Sail model, from the loaded words through RET

The buffer, AAD and stack addresses, their lengths, and the constants'
address are public. The key, nonce and every byte are secret, so no fetched
PC or data address depends on them. -/

open ArmPilot.Routine Rind.AArch64.ChaCha20Poly1305 rind.aarch64.aapcs64
namespace rind.aarch64.chacha20poly1305asm

set_option maxHeartbeats 4000000

theorem seal_sail_dit :
    (∀ s, Pre s → ∃ t s', SailRun sealProg s t s' ∧ SealPost s s' ∧ s'.vg.dit = s.vg.dit) ∧
      SailCT sealProg Pre Pub ∧ ∃ s, Pre s :=
  sailFunction (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun _ _ post => post.1.abi.1 .x30 (by decide))
    ⟨fun s h => let ⟨t, s', e, p⟩ := seal_correct.1 s h; ⟨t, s', e, p, dit.kept (by decide +kernel) e⟩,
      seal_correct.2⟩

theorem open_sail_dit :
    (∀ s, Pre s → ∃ t s', SailRun openProg s t s' ∧ OpenPost s s' ∧ s'.vg.dit = s.vg.dit) ∧
      SailCT openProg Pre Pub ∧ ∃ s, Pre s :=
  sailFunction (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun _ _ post => post.1.abi.1 .x30 (by decide))
    ⟨fun s h => let ⟨t, s', e, p⟩ := open_correct.1 s h; ⟨t, s', e, p, dit.kept (by decide +kernel) e⟩,
      open_correct.2⟩

theorem seal_sail :
    (∀ s, Pre s → ∃ t s', SailRun sealProg s t s' ∧ SealPost s s') ∧
      SailCT sealProg Pre Pub ∧ ∃ s, Pre s :=
  ⟨fun s h => let ⟨t, s', r, p, _⟩ := seal_sail_dit.1 s h; ⟨t, s', r, p⟩, seal_sail_dit.2⟩

theorem open_sail :
    (∀ s, Pre s → ∃ t s', SailRun openProg s t s' ∧ OpenPost s s') ∧
      SailCT openProg Pre Pub ∧ ∃ s, Pre s :=
  ⟨fun s h => let ⟨t, s', r, p, _⟩ := open_sail_dit.1 s h; ⟨t, s', r, p⟩, open_sail_dit.2⟩

theorem seal_released : object release.chacha20poly1305.chacha20_poly1305_seal.body =
    ⟨Rind.AArch64.function sealProg⟩ := by release_words

theorem open_released : object release.chacha20poly1305.chacha20_poly1305_open.body =
    ⟨Rind.AArch64.function openProg⟩ := by release_words

end rind.aarch64.chacha20poly1305asm
