module

public import VerifiedGarbage.TCB.Registration
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.EcKey.X86_64.Scrub.Out
import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.VerifiedAdx
import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.VerifiedIfma
import VerifiedGarbage.Proof.EcKey.X86_64.P384.VerifiedAdx
import VerifiedGarbage.Proof.Weierstrass.X86_64.CodeErase
public import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.EcKey.X86_64.P384.LitIfma
public import VerifiedGarbage.Impl.EcKey.P384.X86_64.Ifma
public import VerifiedGarbage.Proof.EcKey.X86_64.P384.Verified
import VerifiedGarbage.Proof.Framework.LitShare
public import VerifiedGarbage.Proof.EcKey.X86_64.Main
import VerifiedGarbage.Proof.EcKey.X86_64.P384.Lit
import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.LitIfma
import VerifiedGarbage.Proof.Weierstrass.X86_64.FieldErase
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.VerifiedAdx
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CodeErase
meta import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
meta import VerifiedGarbage.Proof.EcKey.X86_64.P384.LitIfma
meta import VerifiedGarbage.Proof.EcKey.X86_64.P384.Verified
meta import VerifiedGarbage.Impl.EcKey.P384.X86_64.Ifma
meta import VerifiedGarbage.Proof.Framework.LitShare
meta import VerifiedGarbage.Proof.EcKey.X86_64.Main
meta import VerifiedGarbage.Proof.EcKey.X86_64.P384.Lit
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.LitIfma
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.FieldErase

/-!
# P-384 public keys on x86-64 with AVX512_IFMA: `Verified`

As `VerifiedAdx.lean`, with `[d]G` by the comb in vectors.
-/

@[expose] public section

namespace VG.Proof.EcKey.X86_64.P384

open VG VG.X86_64 VG.Impl.Ecdsa.X86_64 VG.Impl.EcKey.X86_64
open VG.Proof.Ecdsa.X86_64 VG.Proof.Ecdsa.X86_64.P384

/-- `publicKeyP384Ifma` without its displacements, as a literal of shared blocks
(`materialize_shared`): what its checks of every instruction evaluate
(`Proof/Weierstrass/X86_64/CodeErase.lean`). -/
def publicKeyP384IfmaErased : Prog isa := Code.erase publicKeyP384Ifma

materialize_shared publicKeyP384IfmaErased

/-- `InlineOkN`, calls nested two deep, checked once for every theorem that
needs it. -/
theorem pk_inlineOk_ifma : publicKeyP384Ifma.InlineOkN 2 = true := by lit_decide

theorem pk_inlineAll_ifma : publicKeyP384Ifma.inlineAll = publicKeyP p384x mulBaseP384Ifma.inline := by kernel_rfl

theorem pk_x86_ifma (hL : Weierstrass.Law Spec.P384.curve)
    (hT : Weierstrass.CombOkW Spec.P384.curve 7 55 Impl.P384.p384Comb7 Impl.P384.p384Comb7Start)
    (hI : Weierstrass.X86_64.InvSounds) (s : State) (hs : pkX86_64.pre s) :
    ∃ t s', Exec isa publicKeyP384Ifma.inlineAll s t s' ∧ abiPreserved s s' ∧ pkX86_64.post s s' := by
  obtain ⟨t, s', he, hsv, hpost⟩ := publicKey_okP (p384x_ok hI).toBaseCfgOk hL (mulBaseIfma_gMul hI hL hT) (pre_of_x hs)
  rw [← pk_inlineAll_ifma] at he
  have hsp := Code.clobbers_rsp_of_inlineOkN pk_inlineOk_ifma
  have F := (Exec.regions he (Code.noCalls_inlineAll pk_inlineOk_ifma)).2.2
  obtain ⟨-, hwr, -, -, -, hro, hrs, -, -, -⟩ := hs
  refine ⟨t, s', he, abiPreserved_of_exec (by
    refine Code.allInstrs_inlineAll ?_
    rw [← Code.allInstrs_mapBlocks (f := Instr.erase) fun i => by rw [loadsMxcsr_erase]]
    show publicKeyP384IfmaErased.allInstrs _ = true
    lit_decide) he
    ⟨fun r hr => ?_, ?_⟩, post_of_x hpost⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hsv _ (by decide)
    · exact hsv _ (by decide)
    · exact Exec.gpr hsp he
    · exact hsv _ (by decide)
    · exact hsv _ (by decide)
    · exact hsv _ (by decide)
    · exact hsv _ (by decide)
  · rw [hwr] at F
    exact F.readW (r := ⟨s.gpr .rsp, 8⟩) (Region.contains_self _ _) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro r (rfl | rfl)
      · exact hro
      · exact hrs) (by decide)

theorem pk_ct_ifma : ConstantTime isa pkX86_64.pre pkX86_64.pub publicKeyP384Ifma := by
  refine VG.Taint.constantTime (A := taintSym ["VG_P384_COMB"]) (Taint.ofRegs [.rdi, .rsi, .rdx, .rsp]) ?_ (by taint_decide)
  exact fun _ _ _ _ ⟨h0, h1, h2, h3, hsy⟩ => ⟨Taint.agree_ofRegs fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3
      · exact h0, fun n hn => by simp only [List.mem_singleton] at hn; subst hn; exact hsy⟩

theorem pk_verified_ifma (hL : Weierstrass.Law Spec.P384.curve)
    (hT : Weierstrass.CombOkW Spec.P384.curve 7 55 Impl.P384.p384Comb7 Impl.P384.p384Comb7Start)
    (hI : Weierstrass.X86_64.InvSounds) :
    Verified X86_64.target publicKeyP384Ifma
      (Spec.EcKey.P384.inst.publicKeyContract (X86_64.abi.withConsts p384.combConsts) 16) :=
  Verified.of_inlineAll_ct pk_inlineOk_ifma (by decide) (pk_x86_ifma hL hT hI) pk_ct_ifma implies16
    (fun _ h => Sig.clearN_of_pre_consts (d := 1) h) pk_patch


theorem publicKeyIfma_codeSp : (publicKeyP384Ifma).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `vg_ec_p384_public_key_ifma` as emitted (`Impl.EcKey.X86_64.Fn.publicKeyP384Ifma`), its cleanup included, meets its contract in
constant time and returns without secret residue. -/
theorem publicKeyIfma_scrubbed (hL : Weierstrass.Law Spec.P384.curve)
    (hT : Weierstrass.CombOkW Spec.P384.curve 7 55 Impl.P384.p384Comb7 Impl.P384.p384Comb7Start)
    (hI : Weierstrass.X86_64.InvSounds) :
    VerifiedScrubbed X86_64.target Impl.EcKey.X86_64.Fn.publicKeyP384Ifma
      (Spec.EcKey.P384.publicKeyApi.contract (X86_64.abi.withConsts Impl.Ecdsa.X86_64.p384.combConsts) 16) 32 :=
  X86_64.Scrub.verifiedScrubbedAll (api := Spec.EcKey.P384.publicKeyApi)
    { code := publicKeyP384Ifma
      stack := 16
      verified := pk_verified_ifma hL hT hI
      spSafe := publicKeyIfma_codeSp } .evex (EcKey.X86_64.Scrub.publicKeyOut_consts Spec.EcKey.P384.inst 16 Impl.Ecdsa.X86_64.p384.combConsts)

theorem publicKeyIfma_spSafe : Impl.EcKey.X86_64.Fn.publicKeyP384Ifma.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  X86_64.Scrub.scrubKs_spSafe publicKeyIfma_codeSp

end VG.Proof.EcKey.X86_64.P384
