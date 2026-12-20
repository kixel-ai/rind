module
public import Rind.HypothesisWitness
public import Cosim.ProgsX86_64Roots
public import Rind.Leakage
public import VerifiedGarbage.Spec.X25519.Contract
public import VerifiedGarbage.Spec.Ed25519.Contract
public import VerifiedGarbage.Spec.Ed25519.KeyPair
public import VerifiedGarbage.Spec.Ed25519.ExpandedSign
public import VerifiedGarbage.TCB.X86_64.Target
import all Rind.VgAudit.Artifacts.X25519.X86_64
import all Rind.VgAudit.Artifacts.Ed25519.X86_64
import all VerifiedGarbage.Artifacts.X25519.X86_64
import all VerifiedGarbage.Artifacts.Ed25519.X86_64
public section

/-!
VG's checked assembly leakage contracts. `Rind.VgAudit` binds each program
to vg-print and supplies the constant-time proof from its registration.
Every input of Ed25519 verification is public.
These results cover the assembly alone.
-/

namespace rind.x86_64

open VG rind.leakage

@[expose] def xExchangeInputs : Inputs X86_64.isa :=
  inputs X86_64.abi 24 { params := [("out", .array true .u8 32), ("scalar", .array false .u8 32),
    ("point", .array false .u8 32), ("scratch", .array true .u64 512)], ret := some .u32 }
    (writeArgs := false)

theorem vg_x25519_exchange_ifma_ct :
    ConstantTime X86_64.isa xExchangeInputs.pre xExchangeInputs.pub
      Cosim.ProgsX86_64.exchangeIfma :=
  rind.vg.x86_64.vg_x25519_exchange_ifma.ct

theorem vg_x25519_exchange_ifma_ct.witness : hypotheses_of% vg_x25519_exchange_ifma_ct :=
  rind.vg.paired rind.vg.x86_64.vg_x25519_exchange_ifma.artifact
    (fun _ => ⟨⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

theorem vg_x25519_base_ifma_ct :
    ConstantTime X86_64.isa (Spec.X25519.x25519BaseContract
        (X86_64.abi.withConsts Impl.Ed25519.X86_64.combConsts) 8).pre
      (Spec.X25519.x25519BaseContract
        (X86_64.abi.withConsts Impl.Ed25519.X86_64.combConsts) 8).pub
      Impl.X25519.X86_64.Base.Fn.x25519BaseIfma :=
  rind.vg.x86_64.vg_x25519_base_ifma.ct

theorem vg_x25519_base_ifma_ct.witness : hypotheses_of% vg_x25519_base_ifma_ct :=
  rind.vg.paired rind.vg.x86_64.vg_x25519_base_ifma.artifact
    (fun _ => ⟨⟨⟨rfl, rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

theorem vg_ed25519_key_pair_avx2_ifma_ct :
    ConstantTime X86_64.isa (Spec.Ed25519.keyPairContract
        (X86_64.abi.withConsts Impl.Ed25519.X86_64.combConsts) 1632).pre
      (Spec.Ed25519.keyPairContract
        (X86_64.abi.withConsts Impl.Ed25519.X86_64.combConsts) 1632).pub
      Cosim.ProgsX86_64.keyPair :=
  rind.vg.x86_64.vg_ed25519_key_pair_avx2_ifma.ct

theorem vg_ed25519_key_pair_avx2_ifma_ct.witness : hypotheses_of% vg_ed25519_key_pair_avx2_ifma_ct :=
  rind.vg.paired rind.vg.x86_64.vg_ed25519_key_pair_avx2_ifma.artifact
    (fun _ => ⟨⟨⟨rfl, rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

theorem vg_ed25519_sign_expanded_avx2_ifma_ct :
    ConstantTime X86_64.isa (Spec.Ed25519.signExpandedContract
        (X86_64.abi.withConsts Impl.Ed25519.X86_64.combConsts) 264).pre
      (Spec.Ed25519.signExpandedContract
        (X86_64.abi.withConsts Impl.Ed25519.X86_64.combConsts) 264).pub
      (Impl.Ed25519.X86_64.SignCached.Fn.signExpanded .avx Impl.Ed25519.X86_64.scalarBase_ifma
        "_ifma" .avx2 "_avx2") :=
  rind.vg.x86_64.vg_ed25519_sign_expanded_avx2_ifma.ct

theorem vg_ed25519_sign_expanded_avx2_ifma_ct.witness : hypotheses_of% vg_ed25519_sign_expanded_avx2_ifma_ct :=
  rind.vg.paired rind.vg.x86_64.vg_ed25519_sign_expanded_avx2_ifma.artifact
    (fun _ => ⟨⟨⟨rfl, rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

theorem vg_ed25519_verify_avx2_ifma_ct :
    ConstantTime X86_64.isa (Spec.Ed25519.verifyContract
        (X86_64.abi.withConsts Impl.Ed25519.X86_64.baseOddConsts) 184).pre
      (Spec.Ed25519.verifyContract
        (X86_64.abi.withConsts Impl.Ed25519.X86_64.baseOddConsts) 184).pub
      Cosim.ProgsX86_64.verifyAvx2Ifma :=
  rind.vg.x86_64.vg_ed25519_verify_avx2_ifma.ct

theorem vg_ed25519_verify_avx2_ifma_ct.witness : hypotheses_of% vg_ed25519_verify_avx2_ifma_ct :=
  rind.vg.paired rind.vg.x86_64.vg_ed25519_verify_avx2_ifma.artifact
    (fun _ => ⟨⟨⟨⟨rfl, rfl⟩, fun _ _ => rfl⟩, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

end rind.x86_64
