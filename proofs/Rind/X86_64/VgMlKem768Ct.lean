module
public import Rind.HypothesisWitness
public import Cosim.ProgsX86_64Roots
public import VerifiedGarbage.Spec.MlKem.Contract
public import VerifiedGarbage.Spec.MlKem.EncapsH
public import VerifiedGarbage.TCB.X86_64.Target
import all Rind.VgAudit.Artifacts.MlKem.X86_64
import all VerifiedGarbage.Artifacts.MlKem.X86_64
import all Init.Data.Repr
public section

/-!
VG's checked assembly leakage contracts. `Rind.VgAudit` binds each program
to vg-print and supplies the constant-time proof from its registration.
Key generation, encapsulation and decapsulation may reveal the public
matrix seed `ρ` in the encapsulation key. The programs include their emitted
cleanup. Each registration's `VerifiedScrubbed` proof covers that cleanup,
and the theorems here project its constant-time guarantee.
These results cover the assembly alone.
-/

namespace rind.x86_64

open VG VG.Spec.MlKem

theorem vg_mlkem768_keygen_avx512_ct :
    ConstantTime X86_64.isa (keyGenContract X86_64.abi 56).pre (keyGenContract X86_64.abi 56).pub
      Cosim.ProgsX86_64.keygenAvx512 :=
  rind.vg.x86_64.vg_mlkem768_keygen_avx512.ct

theorem vg_mlkem768_keygen_avx512_ct.witness : hypotheses_of% vg_mlkem768_keygen_avx512_ct :=
  rind.vg.paired rind.vg.x86_64.vg_mlkem768_keygen_avx512.artifact
    (fun _ => ⟨⟨⟨rfl, rfl⟩, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

theorem vg_mlkem768_encaps_h_avx512_ct :
    ConstantTime X86_64.isa (encapsHContract X86_64.abi 56).pre (encapsHContract X86_64.abi 56).pub
      Cosim.ProgsX86_64.encapsHAvx512 :=
  rind.vg.x86_64.vg_mlkem768_encaps_h_avx512.ct

theorem vg_mlkem768_encaps_h_avx512_ct.witness : hypotheses_of% vg_mlkem768_encaps_h_avx512_ct :=
  rind.vg.paired rind.vg.x86_64.vg_mlkem768_encaps_h_avx512.artifact
    (fun _ => ⟨⟨⟨rfl, rfl⟩, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

theorem vg_mlkem768_encaps_avx512_ct :
    ConstantTime X86_64.isa (encapsContract X86_64.abi 56).pre (encapsContract X86_64.abi 56).pub
      Cosim.ProgsX86_64.encapsAvx512 :=
  rind.vg.x86_64.vg_mlkem768_encaps_avx512.ct

theorem vg_mlkem768_encaps_avx512_ct.witness : hypotheses_of% vg_mlkem768_encaps_avx512_ct :=
  rind.vg.paired rind.vg.x86_64.vg_mlkem768_encaps_avx512.artifact
    (fun _ => ⟨⟨⟨rfl, rfl⟩, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

theorem vg_mlkem768_decaps_avx512_ct :
    ConstantTime X86_64.isa (decapsContract X86_64.abi 56).pre (decapsContract X86_64.abi 56).pub
      Cosim.ProgsX86_64.decapsAvx512 :=
  rind.vg.x86_64.vg_mlkem768_decaps_avx512.ct

theorem vg_mlkem768_decaps_avx512_ct.witness : hypotheses_of% vg_mlkem768_decaps_avx512_ct :=
  rind.vg.paired rind.vg.x86_64.vg_mlkem768_decaps_avx512.artifact
    (fun _ => ⟨⟨⟨rfl, rfl⟩, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

theorem vg_mlkem768_encaps_h_avx2_ct :
    ConstantTime X86_64.isa (encapsHContract X86_64.abi 56).pre (encapsHContract X86_64.abi 56).pub
      Cosim.ProgsX86_64.encapsHAvx2 :=
  rind.vg.x86_64.vg_mlkem768_encaps_h_avx2.ct

theorem vg_mlkem768_encaps_h_avx2_ct.witness : hypotheses_of% vg_mlkem768_encaps_h_avx2_ct :=
  rind.vg.paired rind.vg.x86_64.vg_mlkem768_encaps_h_avx2.artifact
    (fun _ => ⟨⟨⟨rfl, rfl⟩, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

theorem vg_mlkem768_encaps_avx2_ct :
    ConstantTime X86_64.isa (encapsContract X86_64.abi 56).pre (encapsContract X86_64.abi 56).pub
      Cosim.ProgsX86_64.encapsAvx2 :=
  rind.vg.x86_64.vg_mlkem768_encaps_avx2.ct

theorem vg_mlkem768_encaps_avx2_ct.witness : hypotheses_of% vg_mlkem768_encaps_avx2_ct :=
  rind.vg.paired rind.vg.x86_64.vg_mlkem768_encaps_avx2.artifact
    (fun _ => ⟨⟨⟨rfl, rfl⟩, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

theorem vg_mlkem768_encaps_h_avx_ct :
    ConstantTime X86_64.isa (encapsHContract X86_64.abi 56).pre (encapsHContract X86_64.abi 56).pub
      Cosim.ProgsX86_64.encapsHAvx :=
  rind.vg.x86_64.vg_mlkem768_encaps_h_avx.ct

theorem vg_mlkem768_encaps_h_avx_ct.witness : hypotheses_of% vg_mlkem768_encaps_h_avx_ct :=
  rind.vg.paired rind.vg.x86_64.vg_mlkem768_encaps_h_avx.artifact
    (fun _ => ⟨⟨⟨rfl, rfl⟩, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

theorem vg_mlkem768_encaps_avx_ct :
    ConstantTime X86_64.isa (encapsContract X86_64.abi 56).pre (encapsContract X86_64.abi 56).pub
      Cosim.ProgsX86_64.encapsAvx :=
  rind.vg.x86_64.vg_mlkem768_encaps_avx.ct

theorem vg_mlkem768_encaps_avx_ct.witness : hypotheses_of% vg_mlkem768_encaps_avx_ct :=
  rind.vg.paired rind.vg.x86_64.vg_mlkem768_encaps_avx.artifact
    (fun _ => ⟨⟨⟨rfl, rfl⟩, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

theorem vg_mlkem768_encaps_h_ct :
    ConstantTime X86_64.isa (encapsHContract X86_64.abi 56).pre (encapsHContract X86_64.abi 56).pub
      Cosim.ProgsX86_64.encapsHBase :=
  rind.vg.x86_64.vg_mlkem768_encaps_h.ct

theorem vg_mlkem768_encaps_h_ct.witness : hypotheses_of% vg_mlkem768_encaps_h_ct :=
  rind.vg.paired rind.vg.x86_64.vg_mlkem768_encaps_h.artifact
    (fun _ => ⟨⟨⟨rfl, rfl⟩, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

theorem vg_mlkem768_encaps_ct :
    ConstantTime X86_64.isa (encapsContract X86_64.abi 56).pre (encapsContract X86_64.abi 56).pub
      Cosim.ProgsX86_64.encapsBase :=
  rind.vg.x86_64.vg_mlkem768_encaps.ct

theorem vg_mlkem768_encaps_ct.witness : hypotheses_of% vg_mlkem768_encaps_ct :=
  rind.vg.paired rind.vg.x86_64.vg_mlkem768_encaps.artifact
    (fun _ => ⟨⟨⟨rfl, rfl⟩, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

theorem vg_mlkem768_check_ek_ct :
    ConstantTime X86_64.isa (checkEkContract X86_64.abi).pre
      (checkEkContract X86_64.abi).pub
      Impl.MlKem.X86_64.Fn.checkEk :=
  rind.vg.x86_64.vg_mlkem768_check_ek.ct

theorem vg_mlkem768_check_ek_ct.witness : hypotheses_of% vg_mlkem768_check_ek_ct :=
  rind.vg.paired rind.vg.x86_64.vg_mlkem768_check_ek.artifact
    (fun _ => ⟨⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

theorem vg_mlkem768_check_ek_avx2_ct :
    ConstantTime X86_64.isa (checkEkContract X86_64.abi).pre
      (checkEkContract X86_64.abi).pub
      Impl.MlKem.X86_64.Fn.checkEkAvx2 :=
  rind.vg.x86_64.vg_mlkem768_check_ek_avx2.ct

theorem vg_mlkem768_check_ek_avx2_ct.witness : hypotheses_of% vg_mlkem768_check_ek_avx2_ct :=
  rind.vg.paired rind.vg.x86_64.vg_mlkem768_check_ek_avx2.artifact
    (fun _ => ⟨⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

end rind.x86_64
