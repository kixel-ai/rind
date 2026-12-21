module

import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
import VerifiedGarbage.Proof.Framework.Lit
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
public import VerifiedGarbage.Proof.EcKey.X86_64.Scrub.Out
public import VerifiedGarbage.Proof.Framework.X86_64.ResidueScrub
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Spec.Ecdh.P384
meta import VerifiedGarbage.Proof.EcKey.X86_64.Scrub.Out
meta import VerifiedGarbage.Proof.Framework.X86_64.ResidueScrub
meta import VerifiedGarbage.Proof.Framework.Registration
meta import VerifiedGarbage.Spec.Ecdh.P384
import VerifiedGarbage.Proof.Ecdh.X86_64.P384.Lit
meta import VerifiedGarbage.Proof.Ecdh.X86_64.P384.Lit
public import VerifiedGarbage.Proof.Ecdh.X86_64.Main
public import VerifiedGarbage.Proof.Ecdh.X86_64.P384.Contract
import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.Verified
public import VerifiedGarbage.Proof.Ecdh.X86_64.WinJacA
import VerifiedGarbage.Proof.Weierstrass.X86_64.DoubleIn
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
import VerifiedGarbage.Proof.Ecdh.X86_64.P384.LitErase
public import VerifiedGarbage.Impl.Ecdh.P384.X86_64
import VerifiedGarbage.Proof.Weierstrass.X86_64.WinJLoop
meta import VerifiedGarbage.Proof.Ecdh.X86_64.Main
meta import VerifiedGarbage.Proof.Ecdh.X86_64.P384.Contract
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.Verified
meta import VerifiedGarbage.Proof.Ecdh.X86_64.WinJacA
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.DoubleIn
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
meta import VerifiedGarbage.Proof.Ecdh.X86_64.P384.LitErase
meta import VerifiedGarbage.Impl.Ecdh.P384.X86_64
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.WinJLoop

public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Framework.KernelRfl

/-!
# ECDH over P-384 on x86-64: `Verified`

P-384 is a curve the proof supports (`p384_ok`, and `Law` for its group law
and `InvSounds` for its inversions, which the registration file supplies:
`Proof.P384.law` and the variant's `inv`), so `exchangeWith_ok`, given the
`MulOk` of its scalar multiplication, gives the contract's postcondition:
`exchangeP384` multiplies by the Jacobian window method with an affine table
(`mulQJA_ok`), which needs P-384's prime order and `n mod 32 ≥ 17`
(`n_mod32`), with the doubling in place (`doubleIn_dblOk`, `mulQJP384_ok`);
the callee-saved registers are restored,
`rsp` is never written, and every store is to `out` or `scratch`, which the
return address is apart from (`abiPreserved`). Constant time by taint
tracking: the only branches are on loop counters, and every address is an
argument plus a constant or a counter, so not even the peer's key (which the
contract would let leak) affects timing.
-/

@[expose] public section

namespace VG.Proof.Ecdh.X86_64.P384

open VG VG.X86_64 VG.Impl.Ecdsa.X86_64 VG.Impl.Ecdh.X86_64
open VG.Proof.Ecdsa.X86_64 VG.Proof.Ecdsa.X86_64.P384

theorem pre_of {s : State} (h : ecdhX86_64.pre s) : EPre p384 s := by
  obtain ⟨h1, h2, h3, -, -, h6, h7, -, -, h10, h11⟩ := h
  exact ⟨h1, h2, h3, h6, h7, h10, h11⟩

theorem post_of {s s' : State} (h : EPost p384 s s') : ecdhX86_64.post s s' := by
  unfold EPost at h
  dsimp only [ecdhX86_64]
  revert h
  generalize hq : ex s.mem (s.gpr .rsi) (s.gpr .rdx) = q
  rw [show Spec.Ecdh.exchange p384.C (dk p384 s)
      (Spec.Ecdsa.bytesAt s.mem (s.gpr .rdx) (1 + 2 * p384.C.len)) = ex s.mem (s.gpr .rsi) (s.gpr .rdx) from rfl, hq]
  rcases q with _ | z <;> exact id

/-- P-384's order is at least `17` modulo `32` (it is `19`). -/
theorem n_mod32 : 17 ≤ Spec.P384.curve.n % 32 := by decide

theorem n_ge64 : 64 ≤ Spec.P384.curve.n := by decide

/-- The Jacobian window method with an affine table and the doubling in place
computes `[d]P` on P-384, which has prime order. -/
theorem mulQJP384_ok {c : Cfg} (hc : CfgOk c) (h6 : c.n = 6) (hcC : c.C = Spec.P384.curve)
    (hL : Weierstrass.Law c.C) (hO : Weierstrass.PrimeOrder c.C) :
    MulOk c (Impl.Ecdh.X86_64.Cfg.mulQJA c (Impl.Weierstrass.X86_64.doubleIn c.MH c.rcbSlots)) (mulQJAW c) :=
  mulQJA_ok hc (Or.inr h6) hL hO (Weierstrass.X86_64.doubleIn_dblOk_inl
    (Weierstrass.unitMod_pow_two hc.p_odd _) hL hc.am3 c.hot) (hcC ▸ n_mod32) (hcC ▸ n_ge64)

/-- The code with every call inlined, the products' within
`vg_p384_check_point` too, is the code its proofs run: P-384 with the products of
the check written out (`flat`), the products' calls inlined, and the shared
leaf's inlining the original in-place doubling. -/
theorem exchangeP384_inlineAll : exchangeP384.inlineAll =
    (Impl.Ecdh.X86_64.Cfg.exchangeWith p384 (Impl.Ecdh.X86_64.Cfg.mulQJA p384
      (Impl.Weierstrass.X86_64.doubleIn p384.MH p384.rcbSlots)) true).inline := by kernel_rfl

/-- Calls two deep: the check of the point, and its products. -/
theorem ecdh_inlineOk : exchangeP384.InlineOkN 2 = true := by lit_decide

/-- The exchange `code` of the curve `c`, P-384 with any multiplication, meets the contract if it meets
the proof's postcondition, restoring the callee-saved registers. -/
theorem ecdh_abi_of {c : Cfg} {code : Prog isa} {s : State}
    (h : WP isa code s fun s' => (∀ r ∈ Cfg.saved.map Prod.fst, s'.gpr r = s.gpr r) ∧ EPost c s s')
    (hpost : ∀ s s', EPost c s s' → ecdhX86_64.post s s') (hsp : ∀ i ∈ instrs code, Taint.clobbers i .rsp = false)
    (hn : code.noCalls = true) (hm : code.allInstrs (fun i => !loadsMxcsr i) = true) (hs : ecdhX86_64.pre s) :
    ∃ t s', Exec isa code s t s' ∧ abiPreserved s s' ∧ ecdhX86_64.post s s' := by
  obtain ⟨t, s', he, hsv, hpo⟩ := h
  have F := (Exec.regions he hn).2.2
  obtain ⟨-, hwr, -, -, -, -, -, hro, hrs, -, -⟩ := hs
  refine ⟨t, s', he, abiPreserved_of_exec hm he
    ⟨fun r hr => ?_, ?_⟩, hpost _ _ hpo⟩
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

/-- `ecdh_abi_of` for code whose calls are inlined. -/
theorem ecdh_x86_of {c : Cfg} {code : Prog isa} {s : State}
    (h : WP isa code.inline s fun s' => (∀ r ∈ Cfg.saved.map Prod.fst, s'.gpr r = s.gpr r) ∧ EPost c s s')
    (hpost : ∀ s s', EPost c s s' → ecdhX86_64.post s s') (hi : code.InlineOk = true)
    (hm : code.allInstrs (fun i => !loadsMxcsr i) = true) (hs : ecdhX86_64.pre s) :
    ∃ t s', Exec isa code.inline s t s' ∧ abiPreserved s s' ∧ ecdhX86_64.post s s' :=
  ecdh_abi_of h hpost (Code.clobbers_rsp_of_inlineOk hi) (Code.noCalls_inline hi) (by rw [Code.allInstrs_inline]; exact hm) hs

theorem ecdh_x86 (hL : Weierstrass.Law Spec.P384.curve) (hI : Weierstrass.X86_64.InvSounds)
    (hO : Weierstrass.PrimeOrder Spec.P384.curve) (s : State) (hs : ecdhX86_64.pre s) :
    ∃ t s', Exec isa exchangeP384.inlineAll s t s' ∧ abiPreserved s s' ∧ ecdhX86_64.post s s' := by
  obtain hc : CfgOk p384 := p384_ok hI
  refine ecdh_abi_of (c := p384) ?_ (fun _ _ => post_of)
    (Code.clobbers_rsp_of_inlineOkN ecdh_inlineOk) (Code.noCalls_inlineAll ecdh_inlineOk)
    (Code.allInstrs_inlineAll (by lit_decide)) hs
  rw [exchangeP384_inlineAll]
  exact exchangeWith_ok hc hL (mulQJP384_ok hc rfl rfl hL hO) (mulQJA_w hc) (pre_of hs) true

/-- Constant time by the analysis of the code without its displacements
(`exchangeErased`, `LitErase.lean`), from a taint that knows no region bases. -/
theorem ecdh_ct : ConstantTime isa ecdhX86_64.pre ecdhX86_64.pub exchangeP384 := by
  refine VG.Taint.constantTime_mapBlocks (c' := exchangeErased) taintS_eraseInv
    (Taint.ofRegs [.rdi, .rsi, .rdx, .rcx, .rsp]) rfl ?_ rfl (by taint_decide)
  intro s₁ s₂ _ _ ⟨h0, h1, h2, h3, h4⟩
  refine Taint.agree_ofRegs fun r hr => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h0

/-- The contract with 16 bytes of stack, for the calls' return addresses. -/
theorem impliesBase16 :
    ecdhX86_64.Implies (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P384.inst X86_64.abi 16) :=
  implies.stack16_abi (by
    sig_implies_sat [Spec.EcKey.P384.inst, Spec.Ecdh.Instance.exchangeContract,
      Spec.Ecdh.Instance.exchangeSig, Spec.P384.curve, Spec.EcKey.scratchWords, X86_64.abi,
      X86_64.argRegs, satState] [satState] using satState)

/-- The output is apart from the calls' return addresses. -/
theorem ecdh_patch (s b : State) (hv : Mem) (u : Nat → BitVec 64)
    (hs : (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P384.inst X86_64.abi 16).pre s)
    (hp : ecdhX86_64.post s b) : ecdhX86_64.post s (b.patch (holeN (s.gpr .rsp) 2) hv u) := by
  obtain ⟨-, hwr, -⟩ := impliesBase16.pre s hs
  have hb := Clear.wr_bytes (Sig.clearN_of_pre (d := 1) hs) (p := s.gpr .rdi) (n := 48)
    (by rw [hwr]; simp) (by decide)
  simpa only [ecdhX86_64, State.patch_gpr, EcKey.bytesAt_patch hb] using hp

theorem ecdh_verified (hL : Weierstrass.Law Spec.P384.curve) (hI : Weierstrass.X86_64.InvSounds)
    (hO : Weierstrass.PrimeOrder Spec.P384.curve) :
    Verified X86_64.target exchangeP384 (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P384.inst X86_64.abi 16) :=
  Verified.of_inlineAll_ct ecdh_inlineOk (by decide) (ecdh_x86 hL hI hO) ecdh_ct impliesBase16
    (fun _ h => Sig.clearN_of_pre (d := 1) h) ecdh_patch

/-! ## Without secret residue -/

theorem exchange_codeSp : exchangeP384.all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `vg_ecdh_p384` as emitted (`Impl.Ecdh.X86_64.Fn.exchangeP384`), its cleanup included,
meets its contract in constant time and returns without secret residue. -/
theorem exchange_scrubbed (hL : Weierstrass.Law Spec.P384.curve) (hI : Weierstrass.X86_64.InvSounds)
    (hO : Weierstrass.PrimeOrder Spec.P384.curve) :
    VerifiedScrubbed X86_64.target Impl.Ecdh.X86_64.Fn.exchangeP384 (Spec.Ecdh.P384.exchangeApi.contract X86_64.abi 16) 32 :=
  X86_64.Scrub.verifiedScrubbedAll (api := Spec.Ecdh.P384.exchangeApi)
    { code := exchangeP384
      stack := 16
      verified := ecdh_verified hL hI hO
      spSafe := exchange_codeSp } .sse (VG.Proof.EcKey.X86_64.Scrub.exchangeOut _ _)

theorem exchange_spSafe :
    Impl.Ecdh.X86_64.Fn.exchangeP384.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  X86_64.Scrub.scrubKs_spSafe exchange_codeSp

end VG.Proof.Ecdh.X86_64.P384
