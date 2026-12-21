module

public import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
public import VerifiedGarbage.Spec.Ecdh.P384
public import VerifiedGarbage.Proof.Ecdh.X86_64.Main
public import VerifiedGarbage.Impl.Ecdh.P384.X86_64.Ifma
import VerifiedGarbage.Proof.EcKey.X86_64.Scrub.Out
import VerifiedGarbage.Proof.Framework.X86_64.ResidueScrub
import VerifiedGarbage.Proof.Framework.Registration
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Ecdh.X86_64.P384.LitIfma
public import VerifiedGarbage.Proof.Weierstrass.PrimeOrder
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
public import VerifiedGarbage.Proof.Ecdh.X86_64.P384.Contract
public import VerifiedGarbage.Proof.Ecdh.X86_64.WinJacA
public import VerifiedGarbage.Proof.Ecdh.X86_64.WinJacOdd
import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.VerifiedAdx
public import VerifiedGarbage.Proof.Fe48.X86_64.P384Win
import VerifiedGarbage.Proof.Ecdh.X86_64.P384.Verified
import VerifiedGarbage.Proof.Weierstrass.X86_64.MxcsrInline
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
meta import VerifiedGarbage.Proof.EcKey.X86_64.Scrub.Out
meta import VerifiedGarbage.Proof.Framework.X86_64.ResidueScrub
meta import VerifiedGarbage.Proof.Framework.Registration
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Ecdh.X86_64.P384.LitIfma
meta import VerifiedGarbage.Proof.Ecdh.X86_64.P384.Contract
meta import VerifiedGarbage.Proof.Ecdh.X86_64.Main
meta import VerifiedGarbage.Spec.Ecdh.P384

/-!
# ECDH over P-384 on x86-64 with AVX512_IFMA, and with AVX2: `Verified`

As `Verified.lean`, for `p384x` (`p384` multiplying modulo `p` with BMI2 and
ADX) and code whose window method's loop is in vectors:
`mulQP384Vec_ok` is `mulQJE_with` (`WinJacOdd.lean`) with `vwindow_ok`
(`Proof/Fe48/X86_64/P384Win.lean`) for its window method, which also writes the
vectors' part of the working space and what its inversion does (`eV`).
-/

@[expose] public section

namespace VG.Proof.Ecdh.X86_64.P384

open VG VG.X86_64 VG.Impl.Ecdsa.X86_64 VG.Impl.Ecdh.X86_64
open VG.Proof.Ecdsa.X86_64 VG.Proof.Ecdsa.X86_64.P384

variable {A : Impl.Fe48.X86_64.Vec}

theorem pre_of_x {s : State} (h : ecdhX86_64.pre s) : EPre p384x s := by
  obtain ⟨h1, h2, h3, -, -, h6, h7, -, -, h10, h11⟩ := h
  exact ⟨h1, h2, h3, h6, h7, h10, h11⟩

theorem post_of_x {s s' : State} (h : EPost p384x s s') : ecdhX86_64.post s s' := by
  unfold EPost at h
  dsimp only [ecdhX86_64]
  revert h
  generalize hq : ex s.mem (s.gpr .rsi) (s.gpr .rdx) = q
  rw [show Spec.Ecdh.exchange p384x.C (dk p384x s)
      (Spec.Ecdsa.bytesAt s.mem (s.gpr .rdx) (1 + 2 * p384x.C.len)) = ex s.mem (s.gpr .rsi) (s.gpr .rdx) from rfl, hq]
  rcases q with _ | z <;> exact id

/-- The window method's working space for P-384 leaves the vectors' part (`VLay`). -/
theorem vLay (hI : Weierstrass.X86_64.InvSounds) :
    Proof.Fe48.X86_64.P384.VLay (jwQO p384x) size A where
  lay := jwLayQO (p384x_ok hI) (Or.inr rfl)
  n6 := rfl
  sz := by decide
  sl := by decide +kernel
  tmp := by decide
  mo := by decide
  bits := by decide
  ry := by decide
  dy := by decide
  imm := by decide
  tv := by decide
  tt := by decide
  mt := by decide
  wz := by cases A <;> decide
  xmo := by cases A <;> decide +kernel
  xro := by cases A <;> decide +kernel
  xbits := by cases A <;> decide +kernel
  xtbl := by cases A <;> decide +kernel
  xr := by cases A <;> decide +kernel

/-- The inversion of the table, for the odd windows' configuration. -/
theorem invSpecJO {c : Cfg} (hc : CfgOk c) (h6 : c.n = 6) (hi : c.inverse ≠ none) {base : Addr}
    (hb : ∀ w ∈ invJACallW c, (jwQO c).bits + 5 * (jwQO c).J ≤ w.1 ∨ w.1 + w.2 ≤ (jwQO c).bits) :
    Weierstrass.X86_64.InvSpecJ (jwQO c) c.C base size (Impl.Ecdh.X86_64.Cfg.invJACall c) (invJACallW c) where
  ok := (invSpecJACall hc h6 hi).ok
  w := (invSpecJACall hc h6 hi (base := base)).w
  bits := hb

theorem p_ltO {c : Cfg} (hc : CfgOk c) : c.C.p < 2 ^ (64 * (jwQO c).M.n) := hc.p_lt

theorem oneO {c : Cfg} (hc : CfgOk c) :
    Weierstrass.toM c.C.p (2 ^ (64 * (jwQO c).M.n)) (jwQO c).one = 1 := by
  show Weierstrass.toM c.C.p (2 ^ (64 * c.n)) (c.mont 1) = 1
  rw [toM_cmont hc]; rfl

/-- What the window method writes besides its slots. -/
def eV (A : Impl.Fe48.X86_64.Vec) : List (Nat × Nat) :=
  (2240, 1296) :: (4096, 3840) :: (880, 96) :: (invJACallW p384x ++ Proof.Fe48.X86_64.P384.xz A)

theorem vW : Proof.Fe48.X86_64.P384.VW (jwQO p384x) (eV A) (invJACallW p384x) A where
  v := ⟨List.mem_cons_self, fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ h)))⟩
  t := List.mem_cons_of_mem _ List.mem_cons_self
  d := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  i := fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ h)))
  mo := by cases A <;> decide +kernel
  ro := by cases A <;> decide +kernel
  bits := by cases A <;> decide +kernel
  it := by decide +kernel

/-- The curve's constants as `vwindow_ok` states them. -/
theorem mulQP384Vec_eq : mulQP384Vec A = .seq (.block (Impl.Ecdh.X86_64.Cfg.maskK p384x))
    (.seq (Impl.Ecdh.X86_64.Cfg.jwinPrepO p384x (2 * p384x.C.n))
      (.seq (Impl.Fe48.X86_64.P384.vwindow (jwQO p384x) (Impl.Ecdh.X86_64.Cfg.invJACall p384x)
          (2 * (2 ^ (64 * (jwQO p384x).M.n) * 2 ^ (64 * (jwQO p384x).M.n)) % Proof.Fe48.X86_64.P384.Cv.p) Impl.Fe48.X86_64.P384.rInv A)
        (.block (Impl.Ecdh.X86_64.Cfg.fixSign p384x)))) := by cases A <;> kernel_rfl

theorem n_lt2 : 2 ^ (64 * p384x.n) + 2 * p384x.C.n ≤ 2 * 32 ^ (Impl.Ecdh.X86_64.Cfg.jwinJ p384x - 1) := by
  decide +kernel

/-- The window method with its loop in vectors computes `[d]P` on P-384. -/
theorem mulQP384Vec_ok (hI : Weierstrass.X86_64.InvSounds) (hL : Weierstrass.Law Spec.P384.curve)
    (hO : Weierstrass.PrimeOrder Spec.P384.curve) (hK : Weierstrass.KilledByN Spec.P384.curve) :
    MulOk p384x (mulQP384Vec A) (mulQJW p384x ++ eV A) := by
  rw [mulQP384Vec_eq]
  refine mulQJE_with (p384x_ok hI) (Or.inr rfl) hL hK (by decide) (m := 2) rfl n_lt2
    (by cases A <;> (unfold FixedOk; decide)) (by cases A <;> decide) fun hP k hkJ base s hs hM hF => ?_
  have h1 := vLay (A := A) hI
  have h2 := Weierstrass.unitMod_pow_two (p384x_ok hI).p_odd (64 * (jwQO p384x).M.n)
  have h3 := p_ltO (p384x_ok hI)
  have h4 := oneO (p384x_ok hI)
  have h5 : (jwQO p384x).one < Spec.P384.curve.p := Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide) (p384x_ok hI).p_ge)
  have h6 := invSpecJO (p384x_ok hI) rfl nofun (base := base) (by decide +kernel)
  have h7 := Proof.Fe48.X86_64.P384.toM_ri h2 (ri := Impl.Fe48.X86_64.P384.rInv) (by decide +kernel)
  have hw := Proof.Fe48.X86_64.P384.vwindow_ok h1 vW h2 hL (p384x_ok hI).am3 hO (by decide +kernel) h3 h5 h4 (by decide +kernel) h7 hP hkJ h6 hs hM hF
  refine WP.mono hw fun s' ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, fun hk => e hk⟩

/-- What the multiplication writes keeps the constants, `d` and the flag (`MulW`). -/
theorem mulQP384Vec_w (hI : Weierstrass.X86_64.InvSounds) : MulW p384x (mulQJW p384x ++ eV A) where
  fixed := (mulQJ_w (p384x_ok hI)).fixed.append (by cases A <;> (unfold FixedOk; decide))
  d := apart_append (mulQJ_w (p384x_ok hI)).d (by cases A <;> decide)
  flag := apart_append (mulQJ_w (p384x_ok hI)).flag (by cases A <;> decide)

/-- What the proof of `Verified` needs of an exchange's code: its calls are nested two deep (the parts of the window
method call the products), and inlined at every depth it is the code the proofs run. -/
structure VecCode (A : Impl.Fe48.X86_64.Vec) (code : Prog isa) : Prop where
  ok : code.InlineOkN 2 = true
  all : code.inlineAll = (Impl.Ecdh.X86_64.Cfg.exchangeWith p384x (mulQP384Vec A) true).inline
  mxcsr : code.allInstrs (fun i => !loadsMxcsr i) = true
  ct : ConstantTime isa ecdhX86_64.pre ecdhX86_64.pub code

theorem ecdh_ct_ifma : ConstantTime isa ecdhX86_64.pre ecdhX86_64.pub exchangeP384Ifma := by
  refine VG.Taint.constantTime_mapBlocks (c' := exchangeErasedIfma) taintS_eraseInv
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

theorem ecdh_ct_avx2 : ConstantTime isa ecdhX86_64.pre ecdhX86_64.pub exchangeP384Avx2 := by
  refine VG.Taint.constantTime_mapBlocks (c' := exchangeErasedAvx2) taintS_eraseInv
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

theorem vecCode_ifma : VecCode .ifma exchangeP384Ifma where
  ok := by lit_decide
  all := by kernel_rfl
  mxcsr := by lit_decide
  ct := ecdh_ct_ifma

theorem vecCode_avx2 : VecCode .avx2 exchangeP384Avx2 where
  ok := by lit_decide
  all := by kernel_rfl
  mxcsr := by lit_decide
  ct := ecdh_ct_avx2

theorem implies16 :
    ecdhX86_64.Implies (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P384.inst X86_64.abi 16) :=
  implies.stack_abi (by
    sig_implies_sat [Spec.EcKey.P384.inst, Spec.Ecdh.Instance.exchangeContract,
      Spec.Ecdh.Instance.exchangeSig, Spec.P384.curve, Spec.EcKey.scratchWords, X86_64.abi,
      X86_64.argRegs, satState] [satState] using satState)

/-- The output is apart from the calls' return addresses. -/
theorem ecdh_patch16 (s b : State) (hv : Mem) (u : Nat → BitVec 64)
    (hs : (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P384.inst X86_64.abi 16).pre s)
    (hp : ecdhX86_64.post s b) : ecdhX86_64.post s (b.patch (holeN (s.gpr .rsp) 2) hv u) := by
  obtain ⟨-, hwr, -⟩ := implies16.pre s hs
  have hb := Clear.wr_bytes (Sig.clearN_of_pre (d := 1) hs) (p := s.gpr .rdi) (n := 48)
    (by rw [hwr]; simp) (by decide)
  simpa only [ecdhX86_64, State.patch_gpr, EcKey.bytesAt_patch hb] using hp

theorem ecdh_verified_vec {code : Prog isa} (h : VecCode A code) (hL : Weierstrass.Law Spec.P384.curve) (hI : Weierstrass.X86_64.InvSounds)
    (hO : Weierstrass.PrimeOrder Spec.P384.curve) (hK : Weierstrass.KilledByN Spec.P384.curve) :
    Verified X86_64.target code (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P384.inst X86_64.abi 16) :=
  Verified.of_inlineAll_ct h.ok (by decide)
    (fun s hs => ecdh_abi_of
      (by rw [h.all]; exact exchangeWith_ok (p384x_ok hI) hL (mulQP384Vec_ok hI hL hO hK) (mulQP384Vec_w hI) (pre_of_x hs) true)
      (fun _ _ => post_of_x) (Code.clobbers_rsp_of_inlineOkN h.ok) (Code.noCalls_inlineAll h.ok) (Code.allInstrs_inlineAll h.mxcsr) hs)
    h.ct implies16 (fun _ h => Sig.clearN_of_pre (d := 1) h) ecdh_patch16

/-! ## Without secret residue -/

theorem exchangeIfma_codeSp : exchangeP384Ifma.all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `vg_ecdh_p384_ifma` as emitted (`Impl.Ecdh.X86_64.Fn.exchangeP384Ifma`), its cleanup included,
meets its contract in constant time and returns without secret residue. -/
theorem exchangeIfma_scrubbed (hL : Weierstrass.Law Spec.P384.curve) (hI : Weierstrass.X86_64.InvSounds)
    (hO : Weierstrass.PrimeOrder Spec.P384.curve) (hK : Weierstrass.KilledByN Spec.P384.curve) :
    VerifiedScrubbed X86_64.target Impl.Ecdh.X86_64.Fn.exchangeP384Ifma (Spec.Ecdh.P384.exchangeApi.contract X86_64.abi 16) 32 :=
  X86_64.Scrub.verifiedScrubbedAll (api := Spec.Ecdh.P384.exchangeApi)
    { code := exchangeP384Ifma
      stack := 16
      verified := ecdh_verified_vec vecCode_ifma hL hI hO hK
      spSafe := exchangeIfma_codeSp } .evex (VG.Proof.EcKey.X86_64.Scrub.exchangeOut _ _)

theorem exchangeIfma_spSafe :
    Impl.Ecdh.X86_64.Fn.exchangeP384Ifma.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  X86_64.Scrub.scrubKs_spSafe exchangeIfma_codeSp

theorem exchangeAvx2_codeSp : exchangeP384Avx2.all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `vg_ecdh_p384_avx2` as emitted (`Impl.Ecdh.X86_64.Fn.exchangeP384Avx2`), its cleanup included,
meets its contract in constant time and returns without secret residue. -/
theorem exchangeAvx2_scrubbed (hL : Weierstrass.Law Spec.P384.curve) (hI : Weierstrass.X86_64.InvSounds)
    (hO : Weierstrass.PrimeOrder Spec.P384.curve) (hK : Weierstrass.KilledByN Spec.P384.curve) :
    VerifiedScrubbed X86_64.target Impl.Ecdh.X86_64.Fn.exchangeP384Avx2 (Spec.Ecdh.P384.exchangeApi.contract X86_64.abi 16) 32 :=
  X86_64.Scrub.verifiedScrubbedAll (api := Spec.Ecdh.P384.exchangeApi)
    { code := exchangeP384Avx2
      stack := 16
      verified := ecdh_verified_vec vecCode_avx2 hL hI hO hK
      spSafe := exchangeAvx2_codeSp } .avx (VG.Proof.EcKey.X86_64.Scrub.exchangeOut _ _)

theorem exchangeAvx2_spSafe :
    Impl.Ecdh.X86_64.Fn.exchangeP384Avx2.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  X86_64.Scrub.scrubKs_spSafe exchangeAvx2_codeSp

end VG.Proof.Ecdh.X86_64.P384
