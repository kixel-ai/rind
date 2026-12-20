module
public import Rind.HypothesisWitness
public import Cosim.ProgsAArch64
public import VerifiedGarbage.Proof.Variants.MdHash.AArch64
public import VerifiedGarbage.Spec.Pbkdf2.Generic
public import VerifiedGarbage.TCB.AArch64.Target
public import VerifiedGarbage.TCB.Registration
import all Rind.VgAudit.Artifacts.Pbkdf2Sha1.AArch64
import all Rind.VgAudit.Artifacts.Pbkdf2Sha256.AArch64
import all Rind.VgAudit.Artifacts.Pbkdf2Sha384.AArch64
import all Rind.VgAudit.Artifacts.Pbkdf2Sha512.AArch64
import all VerifiedGarbage.Artifacts.Pbkdf2Sha1.AArch64
import all VerifiedGarbage.Artifacts.Pbkdf2Sha256.AArch64
import all VerifiedGarbage.Artifacts.Pbkdf2Sha384.AArch64
import all VerifiedGarbage.Artifacts.Pbkdf2Sha512.AArch64
public section

/-!
VG's checked assembly leakage contracts. `Rind.VgAudit` binds each program
to vg-print and supplies the constant-time proof from its registration.
The password and salt are secret. Their lengths and the iteration count are
public, as are the addresses of the indirect callees.
These results cover the assembly alone.
-/

namespace rind.aarch64

open VG

open VG.Proof.Variants.MdHash.AArch64

theorem vg_pbkdf2_hmac_sha1_sha2_ct :
    ConstantTime AArch64.isa (Spec.Hmac.sha1I.pbkdf2Contract
        (AArch64.abi.withFns sha1Sha2.H.addrs) (16 + 8 * Spec.Hmac.sha1I.pbkdf2Scratch + 64)).pre
      (Spec.Hmac.sha1I.pbkdf2Contract
        (AArch64.abi.withFns sha1Sha2.H.addrs) (16 + 8 * Spec.Hmac.sha1I.pbkdf2Scratch + 64)).pub
      (Cosim.Progs.pbkdf2 "sha1" "sha1" "_sha2" Impl.Sha1.AArch64.Stream.params 20 56
        Impl.Sha1.AArch64.Stream.init Impl.Sha1.AArch64.Sha2.compress) :=
  rind.vg.aarch64.vg_pbkdf2_hmac_sha1_sha2.ct

theorem vg_pbkdf2_hmac_sha1_sha2_ct.witness : hypotheses_of% vg_pbkdf2_hmac_sha1_sha2_ct :=
  rind.vg.paired rind.vg.aarch64.vg_pbkdf2_hmac_sha1_sha2.artifact
    (fun _ => ⟨⟨⟨rfl, rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

theorem vg_pbkdf2_hmac_sha256_sha2_ct :
    ConstantTime AArch64.isa (Spec.Hmac.sha256I.pbkdf2Contract
        (AArch64.abi.withFns sha256Sha2.H.addrs) (16 + 8 * Spec.Hmac.sha256I.pbkdf2Scratch + 64)).pre
      (Spec.Hmac.sha256I.pbkdf2Contract
        (AArch64.abi.withFns sha256Sha2.H.addrs) (16 + 8 * Spec.Hmac.sha256I.pbkdf2Scratch + 64)).pub
      (Cosim.Progs.pbkdf2 "sha256" "sha256" "_sha2" Impl.Sha256.AArch64.Stream.params 32 104
        Impl.Sha256.AArch64.Stream.init Impl.Sha256.AArch64.Sha2.compress) :=
  rind.vg.aarch64.vg_pbkdf2_hmac_sha256_sha2.ct

theorem vg_pbkdf2_hmac_sha256_sha2_ct.witness : hypotheses_of% vg_pbkdf2_hmac_sha256_sha2_ct :=
  rind.vg.paired rind.vg.aarch64.vg_pbkdf2_hmac_sha256_sha2.artifact
    (fun _ => ⟨⟨⟨rfl, rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

theorem vg_pbkdf2_hmac_sha384_sha512_ct :
    ConstantTime AArch64.isa (Spec.Hmac.sha384I.pbkdf2Contract
        (AArch64.abi.withFns sha384Sha3.H.addrs) (16 + 8 * Spec.Hmac.sha384I.pbkdf2Scratch + 64)).pre
      (Spec.Hmac.sha384I.pbkdf2Contract
        (AArch64.abi.withFns sha384Sha3.H.addrs) (16 + 8 * Spec.Hmac.sha384I.pbkdf2Scratch + 64)).pub
      (Cosim.Progs.pbkdf2 "sha384" "sha512" "_sha512" Impl.Sha512.AArch64.Stream.params 48 234
        (Impl.Sha512.AArch64.Stream.init Spec.Sha512.H0_384) Impl.Sha512.AArch64.Sha3.compress) :=
  rind.vg.aarch64.vg_pbkdf2_hmac_sha384_sha512.ct

theorem vg_pbkdf2_hmac_sha384_sha512_ct.witness : hypotheses_of% vg_pbkdf2_hmac_sha384_sha512_ct :=
  rind.vg.paired rind.vg.aarch64.vg_pbkdf2_hmac_sha384_sha512.artifact
    (fun _ => ⟨⟨⟨rfl, rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

theorem vg_pbkdf2_hmac_sha512_sha512_ct :
    ConstantTime AArch64.isa (Spec.Hmac.sha512I.pbkdf2Contract
        (AArch64.abi.withFns sha512Sha3.H.addrs) (16 + 8 * Spec.Hmac.sha512I.pbkdf2Scratch + 64)).pre
      (Spec.Hmac.sha512I.pbkdf2Contract
        (AArch64.abi.withFns sha512Sha3.H.addrs) (16 + 8 * Spec.Hmac.sha512I.pbkdf2Scratch + 64)).pub
      (Cosim.Progs.pbkdf2 "sha512" "sha512" "_sha512" Impl.Sha512.AArch64.Stream.params 64 234
        (Impl.Sha512.AArch64.Stream.init Spec.Sha512.H0_512) Impl.Sha512.AArch64.Sha3.compress) :=
  rind.vg.aarch64.vg_pbkdf2_hmac_sha512_sha512.ct

theorem vg_pbkdf2_hmac_sha512_sha512_ct.witness : hypotheses_of% vg_pbkdf2_hmac_sha512_sha512_ct :=
  rind.vg.paired rind.vg.aarch64.vg_pbkdf2_hmac_sha512_sha512.artifact
    (fun _ => ⟨⟨⟨rfl, rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

end rind.aarch64
