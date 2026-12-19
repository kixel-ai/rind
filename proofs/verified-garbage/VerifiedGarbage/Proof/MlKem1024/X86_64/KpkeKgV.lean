module

import VerifiedGarbage.Proof.MlKem.X86_64.NttR.Lit
meta import VerifiedGarbage.Proof.MlKem.X86_64.NttR.Lit
public import VerifiedGarbage.Impl.MlKem1024.X86_64.Kem
public import VerifiedGarbage.Proof.MlKem.X86_64.KpkeKg
import VerifiedGarbage.Proof.MlKem.X86_64.KpkeKgV
import VerifiedGarbage.Proof.MlKem1024.X86_64.KpkeEncV
import VerifiedGarbage.Proof.MlKem.X86_64.KpkeEncV
import VerifiedGarbage.Proof.MlKem.X86_64.Kg512
import VerifiedGarbage.Proof.MlKem.X86_64.Lit
meta import VerifiedGarbage.Proof.MlKem.X86_64.Kg512
meta import VerifiedGarbage.Proof.MlKem.X86_64.Lit
import VerifiedGarbage.Proof.Framework.X86_64.RelCT
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Impl.MlKem1024.X86_64.Kem
meta import VerifiedGarbage.Proof.MlKem.X86_64.KpkeKg
meta import VerifiedGarbage.Proof.MlKem.X86_64.KpkeKgV
meta import VerifiedGarbage.Proof.MlKem1024.X86_64.KpkeEncV
meta import VerifiedGarbage.Proof.MlKem.X86_64.KpkeEncV
meta import VerifiedGarbage.Proof.Framework.X86_64.RelCT
meta import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Framework.Offset

/-!
# ML-KEM-1024 on x86-64: `vg_mlkem1024_kpke_keygen`, verified

The proof of `Proof/MlKem/X86_64/KpkeKg.lean` for ML-KEM-1024 with AVX2, its
constant time, and its contract implying the shared one of
`Proof/MlKem/Kpke16Contract.lean`.
-/

@[expose] public section

namespace VG.Proof.MlKem1024.X86_64

open VG VG.X86_64 VG.Impl.MlKem.X86_64 VG.Impl.MlKem.X86_64.Kpke16 VG.Impl.MlKem1024.X86_64
open VG.Proof.MlKem.X86_64
open VG.Spec.MlKem
open VG.Proof.MlKem

theorem kpkeKg1024_ct (M : KMul) :
    ConstantTime isa (kpkeKgK kem1024).pre (kpkeKgK kem1024).pub (M.kg kem1024) := by
  cases M with
  | avx512 => exact VG.Taint.constantTime (A := taint) _ (kpkeKg_agree kem1024) (by taint_decide)
  | avx2 =>
  rw [KMul.kg, kpkeKg]
  refine RelCT.constantTime (Q := fun _ _ => True) (RelCT.seq
    (R := fun (s₁ s₂ : State) => ∀ r ∈ [Reg.rbx, .rbp, .r12, .r13, .r15, .rsp], s₁.gpr r = s₂.gpr r) ?_ ?_)
  · refine ((RelCT.taintRegs (τ := X86_64.Taint.ofRegs [.rdi, .rsi, .rdx, .rcx, .r8, .rsp])
      (fun x y h => kpkeKg_agree kem1024 x y h.1 h.2.1 h.2.2) [] (by taint_decide)).wpDep
      (F := fun σ s => KpkeKg.EO kem1024 σ 0 0 s) fun s₁ s₂ h =>
        ⟨KpkeKg.pre_wp keWf1024 kgMul16Y4_correct (by lit_decide) h.1,
          KpkeKg.pre_wp keWf1024 kgMul16Y4_correct (by lit_decide) h.2.1⟩).mono
      (fun _ _ h => h) fun s₁ s₂ ⟨_, σ₁, σ₂, ⟨_, _, hp⟩, e₁, e₂⟩ => kpkeKg_mid hp e₁ e₂
  · exact RelCT.mono (RelCT.taintRegs (τ := X86_64.Taint.ofRegs [.rbx, .rbp, .r12, .r13, .r15, .rsp])
      (fun x y h => X86_64.Taint.agree_ofRegs h) [] (by taint_decide)) (fun _ _ h => h) fun _ _ _ => trivial

theorem kpkeKg1024_ctl : ctlOk (kpkeKg kem1024 .avx2 keygenMul16Y) = true ∧ ctlOk (KMul.avx512.kg kem1024) = true := by lit_decide

theorem kpkeKg1024_correct (M : KMul) (s : State) (hs : (kpkeKgK kem1024).pre s) :
    ∃ t s', Exec isa (M.kg kem1024) s t s' ∧ abiPreserved s s' ∧ (kpkeKgK kem1024).post s s' := by
  cases M with
  | avx2 => exact KpkeKg.kpkeKg_correct PrimsOk.avx2 keWf1024 kgMul16Y4_correct (by lit_decide) (by lit_decide) kpkeKg1024_ctl.1 s hs
  | avx512 =>
    obtain ⟨t, s', he, hg, hq⟩ := Z.wp_keygen (KpkeKg.ep hs) (by decide) (by decide)
    exact ⟨t, s', he, abiPreserved_of_ctl kpkeKg1024_ctl.2 he hg, hq⟩

end VG.Proof.MlKem1024.X86_64
