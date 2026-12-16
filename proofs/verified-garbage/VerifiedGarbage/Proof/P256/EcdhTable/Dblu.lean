module

import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.AllocatedCall
public import VerifiedGarbage.Impl.P256.EcdhTable
public import VerifiedGarbage.Proof.P256.EcdhJac.State
import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.Kernel
public import VerifiedGarbage.Proof.Framework.AArch64.Taint
public import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.Observed
public import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.Checked
import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.Snapshot
import VerifiedGarbage.Proof.Ed25519.AArch64.RowAcc
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Weierstrass.CombLay
meta import VerifiedGarbage.Impl.P256.EcdhTable
meta import VerifiedGarbage.Proof.P256.EcdhJac.State
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.Kernel
meta import VerifiedGarbage.Proof.Framework.AArch64.Taint
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.Observed
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.Checked
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.Snapshot
meta import VerifiedGarbage.Proof.Ed25519.AArch64.RowAcc
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Weierstrass.CombLay

@[expose] public section

namespace VG.Proof.P256.EcdhTable.Dblu
open VG VG.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64
open VG.Proof.Weierstrass.AArch64.Forward

def original := VG.Impl.P256.EcdhTable.raw true
def optimized := VG.Impl.P256.EcdhTable.code true
materialize_value leftCode := original
materialize_value rightCode := optimized
forward_state bundle :=
  let ns := (buildPair 8192 original optimized).getD ⟨.empty,.empty⟩
  (ns,(evalData (certDom ns) 8192 original initialEnv).getD (.empty,.empty,none),
    (evalData (certDom ns) 8192 optimized initialEnv).getD (.empty,.empty,none))
noncomputable def nodes := bundle.1
theorem original_lit : original=leftCode.lit := leftCode.lit_eq
theorem optimized_lit : optimized=rightCode.lit := rightCode.lit_eq

theorem valid : CertValid nodes := valid_of_validK (by decide +kernel)

theorem inputs : Inputs nodes 8192 := inputs_of_allBelow (by decide +kernel)

noncomputable def left : Env Nat := fromData initialEnv bundle.2.1
noncomputable def right : Env Nat := fromData initialEnv bundle.2.2

theorem evalLeft : eval (certDom nodes) 8192 original initialEnv=some left := by
  rw [original_lit]
  exact eval_of_dataK (by kernel_rfl)

theorem evalRight : eval (certDom nodes) 8192 optimized initialEnv=some right := by
  rw [optimized_lit]
  exact eval_of_dataK (by kernel_rfl)

def observe (off : Nat) : Prop := (off<800 ∨ 992≤off ∨ (864≤off ∧ off<928)) ∧ (off<7104 ∨ 7680≤off)
instance (off : Nat) : Decidable (observe off) := by unfold observe; infer_instance

theorem same : ∀ off,observe off → off%8=0 → off+8≤8192 → left.slot off=right.slot off :=
  fun off hv _ _ => same_of_sameK observe (by decide +kernel) off hv

theorem leftBound : ∀ i∈original,instrBound i≤8192 := by
  rw [original_lit]; exact bound_of_listAllK (by decide +kernel)

private theorem rightOk : listAllK (instrOkK 8192 (RegSet.ofList (VG.Proof.Weierstrass.AArch64.allocatedRegs))
    VG.Proof.P256.EcdhJac.work) rightCode.lit=true := by decide +kernel

theorem rightBound : ∀ i∈optimized,instrBound i≤8192 := by
  rw [optimized_lit]; exact bound_of_instrOk rightOk

theorem clob : ∀ r∈optimized.flatMap instrClob,r∈VG.Proof.Weierstrass.AArch64.allocatedRegs := by
  rw [optimized_lit]; exact clob_of_instrOk rightOk

theorem writes : ∀ w∈optimized.flatMap instrWrites,
    ∃ w'∈VG.Proof.P256.EcdhJac.work,w'.1≤w.1 ∧ w.1+w.2≤w'.1+w'.2 := by
  rw [optimized_lit]; exact cover_of_instrOk rightOk

noncomputable def checked : CheckedObserved 8192 observe original optimized where
  nodes := nodes
  valid := valid
  initial := initialEnv
  left := left
  right := right
  evalLeft := evalLeft
  evalRight := evalRight
  same := same

open VG.Proof.Mont VG.Proof.Mont.AArch64 VG.Proof.Weierstrass.AArch64

theorem link : ∀ i ∈ instrs (Code.block optimized : Prog isa), vclobbers i .v31 = false := by
  have h : (Code.block optimized : Prog isa).allInstrs (fun i => !vclobbers i .v31) = true := by
    rw [optimized_lit]; decide +kernel
  rw [Code.allInstrs_eq] at h
  intro i hi
  simpa only [Bool.not_eq_true'] using List.all_eq_true.mp h i hi

theorem refine {base : Addr} {s : State} (hs : Scr s base 8192) {Q : State → Prop}
    (hq : ∀ a, VG.Proof.Ed25519.AArch64.Keeps allocatedRegs s a → WP isa (.block original) a Q) :
    WP isa (Impl.P256.EcdhTable.program true) s fun t => ∃ u,Q u ∧
      (∀ off,observe off → off%8=0 → off+8≤8192 →
        word t.mem base off=word u.mem base off) ∧
      AllocatedFrame allocatedRegs base VG.Proof.P256.EcdhJac.work s t := by
  refine WP.mono (VG.Proof.Ecdsa.Verify.AArch64.AllocatedCall.call_wp
    (P := fun a => VG.Proof.Ed25519.AArch64.Keeps allocatedRegs s a)
    (Q := fun t => ∃ u,Q u ∧ ∀ off,observe off → off%8=0 → off+8≤8192 → word t.mem base off=word u.mem base off)
    (base := base) (W := VG.Proof.P256.EcdhJac.work)
    (fun hk _ h => h.trans hk) (fun hk _ ⟨u,hu,hw⟩ => ⟨u,hu,fun off h1 h2 h3 => by rw [hk.mem]; exact hw off h1 h2 h3⟩)
    link (fun a ha => ?_) ⟨fun _ _ => rfl,rfl,rfl,rfl,rfl⟩) fun t ⟨hf,u,hu,hw⟩ => ⟨u,hu,hw,hf⟩
  exact WP.mono (checked.refine (word a.mem base) (by decide) (hs.of_keeps ha allocatedRegs_x0) (initial_rel inputs a base)
    leftBound rightBound (hq a ha)) fun _ ⟨u,hu,hw,hk,hm⟩ => ⟨⟨hk.mono clob,hm.cover writes⟩,u,hu,hw⟩

theorem block_ct : ConstantTime isa (fun _ => True) (AArch64.Taint.Agree (Taint.ofRegs [.x0]))
    (.block optimized) := by
  rw [optimized_lit]
  exact VG.Taint.constantTime (A:=taint) (hc:=.block (List.replicate 5 (Taint.ofRegs [.x0])))
    (Taint.ofRegs [.x0]) (fun _ _ _ _ h => h) (by decide +kernel)

theorem ct : ConstantTime isa (fun _ => True) (AArch64.Taint.Agree (Taint.ofRegs [.x0]))
    (Impl.P256.EcdhTable.program true) := fun _ _ _ _ _ _ _ _ h e₁ e₂ =>
  (VG.Proof.Ecdsa.Verify.AArch64.AllocatedCall.call_relCT (P := AArch64.Taint.Agree (Taint.ofRegs [.x0]))
    (Q := fun _ _ => True)
    (fun k₁ k₂ _ _ ⟨hsp, hr⟩ => ⟨by rw [k₁.sp, k₂.sp, hsp], fun r hr' => by
      have hx : r = .x0 := by simpa [Taint.mem_ofRegs] using hr'
      rw [k₁.gpr _ (by rw [hx]; decide), k₂.gpr _ (by rw [hx]; decide), hr r hr']⟩)
    (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ h e₁ e₂ => ⟨block_ct _ _ _ _ _ _ trivial trivial h e₁ e₂, trivial⟩) _ _ _ _ _ _ h e₁ e₂).1

end VG.Proof.P256.EcdhTable.Dblu
