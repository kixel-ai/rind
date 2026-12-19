module
public import VerifiedGarbage.Proof.MlKem.X86_64.KpkeDec
public import VerifiedGarbage.Impl.MlKem1024.X86_64.Kem

import VerifiedGarbage.Proof.MlKem.X86_64.KpkeDecV
import VerifiedGarbage.Proof.MlKem1024.X86_64.Calls
import VerifiedGarbage.Proof.MlKem.X86_64.Dec512
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.MlKem.X86_64.Dec512
meta import VerifiedGarbage.Proof.MlKem.X86_64.KpkeDec
meta import VerifiedGarbage.Impl.MlKem1024.X86_64.Kem
meta import VerifiedGarbage.Proof.MlKem.X86_64.KpkeDecV
meta import VerifiedGarbage.Proof.MlKem1024.X86_64.Calls
meta import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Framework.Offset

/-!
# ML-KEM-1024 on x86-64: `vg_mlkem1024_kpke_decrypt`, verified

The proof of `Proof/MlKem/X86_64/KpkeDec.lean` for ML-KEM-1024 and each
backend, its constant time, and its contract implying the shared one of
`Proof/MlKem/Kpke16Contract.lean`.
-/

@[expose] public section

namespace VG.Proof.MlKem1024.X86_64

open VG VG.X86_64 VG.Impl.MlKem.X86_64 VG.Impl.MlKem.X86_64.Kpke16 VG.Impl.MlKem1024.X86_64
open VG.Proof.MlKem.X86_64
open VG.Spec.MlKem
open VG.Proof.MlKem

theorem kdWf1024 : KpkeDec.KdWf kem1024 := ⟨.inr rfl, by decide, by decide, by decide⟩

theorem kpkeDec1024_ct (M : KMul) : ConstantTime isa (kpkeDecK kem1024).pre (kpkeDecK kem1024).pub (M.dec kem1024) := by
  cases M
  all_goals exact VG.Taint.constantTime (A := taint) _ (kpkeDec_agree kem1024) (by taint_decide)

theorem kpkeDec1024_ctl : ctlOk (kpkeDec kem1024 .avx2 dmInnerY) = true ∧ ctlOk (KMul.avx512.dec kem1024) = true := by lit_decide

theorem kpkeDec1024_correct (M : KMul) (s : State) (hs : (kpkeDecK kem1024).pre s) :
    ∃ t s', Exec isa (M.dec kem1024) s t s' ∧ abiPreserved s s' ∧ (kpkeDecK kem1024).post s s' := by
  cases M with
  | avx2 =>
    exact KpkeDec.kpkeDec_correct PrimsOk.avx2 calls1024 kdWf1024 dmOkY (by lit_decide) (by lit_decide) (by lit_decide)
      (by lit_decide) kpkeDec1024_ctl.1 s hs
  | avx512 =>
    obtain ⟨t, s', he, hg, hq⟩ := Z.wp_dec hs (.inr ⟨rfl, rfl, rfl⟩)
    exact ⟨t, s', he, abiPreserved_of_ctl kpkeDec1024_ctl.2 he hg, hq⟩

end VG.Proof.MlKem1024.X86_64
