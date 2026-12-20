module
public import Rind.HypothesisWitness
public import Cosim.ProgsAArch64
public import VerifiedGarbage.Spec.ChaCha20Poly1305.Contract
public import Rind.VgLeakage
public import VerifiedGarbage.TCB.AArch64.Target
import all Rind.VgAudit.Artifacts.ChaCha20Poly1305.AArch64
import all VerifiedGarbage.Artifacts.ChaCha20Poly1305.AArch64
public section

/-!
VG's checked assembly leakage contracts. `Rind.VgAudit` binds each program
to vg-print and supplies the constant-time proof from its registration.
The open contract includes the authentication outcome in the public data.
These results cover the assembly alone.
-/

namespace rind.aarch64

open VG rind.leakage

theorem vg_chacha20_poly1305_seal_sve2_ct :
    ConstantTime AArch64.isa (sealContract AArch64.abi 1280).pre (sealContract AArch64.abi 1280).pub
      Cosim.Progs.chacha20Poly1305SealSve2 :=
  rind.vg.aarch64.vg_chacha20_poly1305_seal_sve2.ct

theorem vg_chacha20_poly1305_seal_sve2_ct.witness : hypotheses_of% vg_chacha20_poly1305_seal_sve2_ct :=
  rind.vg.paired rind.vg.aarch64.vg_chacha20_poly1305_seal_sve2.artifact
    (fun _ => ⟨⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

theorem vg_chacha20_poly1305_open_sve2_ct :
    ConstantTime AArch64.isa (openZeroContract AArch64.abi 1312).pre (openZeroContract AArch64.abi 1312).pub
      Cosim.Progs.chacha20Poly1305OpenSve2 := by
  rw [openZero_eq]
  exact rind.vg.aarch64.vg_chacha20_poly1305_open_sve2.ct

theorem vg_chacha20_poly1305_open_sve2_ct.witness : hypotheses_of% vg_chacha20_poly1305_open_sve2_ct := by
  rw [openZero_eq]
  exact rind.vg.paired rind.vg.aarch64.vg_chacha20_poly1305_open_sve2.artifact
    (fun _ => ⟨⟨⟨rfl, rfl⟩, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

theorem vg_chacha20_poly1305_seal_neon_ct :
    ConstantTime AArch64.isa (sealContract AArch64.abi 1280).pre
      (sealContract AArch64.abi 1280).pub
      (Impl.ChaCha20Poly1305.AArch64.Fn.sealWhole .neon true) :=
  rind.vg.aarch64.vg_chacha20_poly1305_seal_neon.ct

theorem vg_chacha20_poly1305_seal_neon_ct.witness : hypotheses_of% vg_chacha20_poly1305_seal_neon_ct :=
  rind.vg.paired rind.vg.aarch64.vg_chacha20_poly1305_seal_neon.artifact
    (fun _ => ⟨⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

theorem vg_chacha20_poly1305_open_neon_ct :
    ConstantTime AArch64.isa (openZeroContract AArch64.abi 1312).pre
      (openZeroContract AArch64.abi 1312).pub
      (Impl.ChaCha20Poly1305.AArch64.Fn.openZero .neon true) := by
  rw [openZero_eq]
  exact rind.vg.aarch64.vg_chacha20_poly1305_open_neon.ct

theorem vg_chacha20_poly1305_open_neon_ct.witness : hypotheses_of% vg_chacha20_poly1305_open_neon_ct := by
  rw [openZero_eq]
  exact rind.vg.paired rind.vg.aarch64.vg_chacha20_poly1305_open_neon.artifact
    (fun _ => ⟨⟨⟨rfl, rfl⟩, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

end rind.aarch64
