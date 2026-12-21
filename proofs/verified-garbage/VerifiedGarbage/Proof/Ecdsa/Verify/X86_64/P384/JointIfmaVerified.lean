module

public import VerifiedGarbage.Spec.Ecdsa.Verify.P384
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Impl.Ecdsa.Verify.P384.X86_64.Ifma
public import VerifiedGarbage.Proof.Fe48.X86_64.P384Joint
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P384.JointCT
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P384.JointVerified
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.JointMain
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.JointIfma
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.JointTiming
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.JointPublic
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.Hash
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P384.JointChecks
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
public import VerifiedGarbage.Proof.Ecdh.X86_64.P384.VerifiedIfma
public import VerifiedGarbage.Proof.Ecdh.X86_64.WinJacOdd
import VerifiedGarbage.Proof.P384.X86_64.JointLayout
import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.VerifiedAdx
import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.JointInput
import VerifiedGarbage.Proof.Ecdsa.X86_64.CombLays
import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.Main
import VerifiedGarbage.Proof.Ecdh.X86_64.Main
import VerifiedGarbage.Proof.Ecdsa.Verify.Curves
import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.EraseChecks
import VerifiedGarbage.Proof.EcKey.X86_64.Scrub.Out
import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P384.JointIfmaLit
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.LitShare
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Fe48.X86_64.P384Joint
public meta import VerifiedGarbage.Proof.Ecdh.X86_64.WinJacOdd
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P384.JointCT
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P384.JointVerified
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.EraseChecks
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P384.JointIfmaLit
meta import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Framework.LitShare
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit

/-!
# ECDSA verification over P-384 on x86-64 with AVX512_IFMA and AVX2: `Verified`

The joint verifiers with `jwindow` for its points meet the contract of `vg_ecdsa_p384_verify`, as the other
joint verifiers do (`JointVerified.lean`).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Verify.X86_64.P384

open VG VG.X86_64 VG.Impl.Mont VG.Impl.Weierstrass VG.Impl.Weierstrass.X86_64 VG.Impl.Ecdsa.X86_64
open VG.Proof.Mont VG.Proof.Mont.X86_64 VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Proof.Ecdsa.X86_64 VG.Proof.Ecdsa.X86_64.P384 VG.Proof.Ecdh.X86_64 Spec.Weierstrass
open VG.Impl.Ecdh.X86_64 (PX PY BP)
open VG.Impl.Fe48.X86_64.P384 (rInv jwindow)
open VG.Impl.Ecdsa.Verify.X86_64 (U V)
open VG.Impl.P384.X86_64 VG.Proof.P384.X86_64
open VG.Proof.Fe48.X86_64 (JSt GTab)
open VG.Proof.Fe48.X86_64.P384 (JWLay JChecks Cv jwWr ofNat_rinv)
open VG.Proof.Ecdh.X86_64.P384 (eV)

variable {A : Impl.Fe48.X86_64.Vec}

/-- The points' code, with its calls inlined but those of the products: where the vectors
leave `Z` zero, the baseline verification's loop over the digits (`windowP384`). -/
abbrev points384VecI (A : Impl.Fe48.X86_64.Vec) : Prog isa :=
  jwindow (jwQO p384x) publicJointAdxF (Impl.Ecdh.X86_64.Cfg.invJACall p384x)
    (2 * (2 ^ (64 * publicJointAdxF.K.M.n) * 2 ^ (64 * publicJointAdxF.K.M.n)) % Cv.p) rInv
    (p384vx.sl U) (p384vx.sl V) (Joint.window publicJointF (jointDouble publicJointF.K)) A

/-- `c` with or without BMI2 and ADX in its products (`Mod.adx`), which change none of its layout. -/
abbrev withAdx (c : Joint.Cfg) (b : Bool) : Joint.Cfg := { c with K := { c.K with M := { c.K.M with adx := b } } }

theorem publicJointAdxF_false : withAdx publicJointAdxF false = publicJointF := by kernel_rfl

section
variable {c c' : Joint.Cfg} {b : Bool} {base T : Addr} {size u v : Nat} {G Q : Point Cv} {win : Prog isa}

theorem inv_withAdx (b : Bool) {E : Nat → Fe Cv} {s : State}
    (h : Weierstrass.X86_64.Inv c.K.M base size Cv.p (· ∈ nafSlots c.K) (winRo c.K) E s) :
    Weierstrass.X86_64.Inv (withAdx c b).K.M base size Cv.p (· ∈ nafSlots (withAdx c b).K) (winRo (withAdx c b).K) E s :=
  ⟨h.scr, h.mod.adx b, h.sl, h.lt, h.val⟩

theorem input_withAdx (b : Bool) {row : JointGeneratorRow c.K.M.n Cv G (jointGTop c)} {s : State}
    (h : JointWindowInput c Cv base T size u v Q row s) : JointWindowInput (withAdx c b) Cv base T size u v Q row s :=
  ⟨h.point, h.affine, h.zero, h.peer, h.generator, h.external⟩

/-- `WinOk` of the loop with the products of `withAdx c b`, for `c`. -/
theorem winOk_withAdx (hc : withAdx c b = c')
    (H : ∀ row : JointGeneratorRow c'.K.M.n Cv G (jointGTop c'), u < 2 ^ Joint.sbits c' → v < 2 ^ Joint.sbits c' →
      Fe48.X86_64.P384.WinOk c' base T size u v Q row win)
    {row : JointGeneratorRow c.K.M.n Cv G (jointGTop c)} (hu : u < 2 ^ Joint.sbits c) (hv : v < 2 ^ Joint.sbits c) :
    Fe48.X86_64.P384.WinOk c base T size u v Q row win := by
  subst hc
  intro s hi hw
  exact WP.mono (H row hu hv s (inv_withAdx b hi) (input_withAdx b hw)) fun _ ⟨f, un⟩ => ⟨⟨f.scr, f.x, f.z, f.point⟩, un⟩

/-- `WinCT` of the loop with the products of `withAdx c b`, for `c`. -/
theorem winCT_withAdx (hc : withAdx c b = c')
    (H : ∀ row : JointGeneratorRow c'.K.M.n Cv G (jointGTop c'), u < 2 ^ Joint.sbits c' → v < 2 ^ Joint.sbits c' →
      Fe48.X86_64.P384.WinCT c' base T size u v Q row win)
    {row : JointGeneratorRow c.K.M.n Cv G (jointGTop c)} (hu : u < 2 ^ Joint.sbits c) (hv : v < 2 ^ Joint.sbits c) :
    Fe48.X86_64.P384.WinCT c base T size u v Q row win := by
  subst hc
  intro E
  exact (H row hu hv E).mono (fun _ _ h => ⟨⟨inv_withAdx b h.1.1, inv_withAdx b h.1.2⟩, input_withAdx b h.2.1, input_withAdx b h.2.2⟩)
    fun _ _ h => h

end

/-- The working space. -/
theorem jw_lay (hI : InvSounds) : JWLay (jwQO p384x) publicJointAdxF size (p384vx.sl U) (p384vx.sl V) (eV A) A where
  vl := Ecdh.X86_64.P384.vLay hI
  jl :=
    { n := rfl, g9 := rfl, sz := by decide, tbl := by decide, wz := by cases A <;> decide, xt := by cases A <;> decide
      xr := by cases A <;> decide, ap := by cases A <;> exact { live := by decide +kernel, mo := by decide +kernel, bits := by decide +kernel, sz := by decide +kernel } }
  zero := rfl
  pt := rfl
  res := rfl
  tmp := rfl
  mod := modOkW_of rfl rfl rfl rfl fun _ h => h
  live := by cases A <;> decide +kernel
  mo := by cases A <;> decide +kernel
  sz := by cases A <;> decide +kernel
  prep := by decide +kernel
  ri := { live := by decide +kernel, mo := by decide +kernel, bits := by decide +kernel, sz := by decide +kernel }
  tri := by decide
  out := by cases A <;> exact { live := by decide +kernel, mo := by decide +kernel, bits := by decide +kernel, sz := by decide +kernel }

theorem jw_frame : FrameLayout p384vx (jwWr (jwQO p384x) publicJointAdxF (eV A) A) := by
  cases A <;> constructor
  all_goals first | (unfold VG.Proof.Ecdsa.X86_64.FixedOk; decide +kernel) | decide +kernel

/-- The taint checks of the loop in vectors and what is around it. -/
theorem jw_checks : JChecks A (jwQO p384x) publicJointAdxF (Impl.Ecdh.X86_64.Cfg.invJACall p384x)
    (2 * (2 ^ (64 * publicJointAdxF.K.M.n) * 2 ^ (64 * publicJointAdxF.K.M.n)) % Cv.p) rInv where
  tab := by cases A <;> exact VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi]) (fun _ _ _ _ h => h) (by taint_decide)
  init := by cases A <;> exact VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi]) (fun _ _ _ _ h => h) (by taint_decide)
  head := by cases A <;> exact VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi, .r10, .rbx]) (fun _ _ _ _ h => h) (by taint_decide)
  qRead := by cases A <;> exact VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi, .rbx]) (fun _ _ _ _ h => h) (by taint_decide)
  qBody := by cases A <;> exact VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi, .r10, .r8, .r15]) (fun _ _ _ _ h => h) (by taint_decide)
  gRead := by cases A <;> exact VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi, .rbx]) (fun _ _ _ _ h => h) (by taint_decide)
  gBody := by cases A <;> exact VG.Taint.constantTime (A := taintSym ["VG_P384_GTAB"]) (Taint.ofRegs [.rdi, .r10, .r8, .r15]) (fun _ _ _ _ h => h) (by taint_decide)
  test := by cases A <;> exact VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rbx]) (fun _ _ _ _ h => h) (by taint_decide)
  out := by cases A <;> exact VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi, .r10]) (fun _ _ _ _ h => h) (by taint_decide)
  zero := by cases A <;> exact VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi]) (fun _ _ _ _ h => h) (by taint_decide)

section
variable (hL : Law Spec.P384.curve)
    (hT : CombOkW Spec.P384.curve 9 1 Impl.P384.p384G9 Impl.P384.p384G9Start)
    (hI : InvSounds) (hO : PrimeOrder Spec.P384.curve)

/-- The generator's table, from what the calling convention gives of it. -/
theorem jw_gtab {s₀ s : State} {g : Reg → BitVec 64} (hp : VPre p384vx s₀) (h : Mid p384vx s₀ (s₀.gpr .rcx) g s) :
    GTab publicJointAdxF (s₀.gpr .rcx) (s₀.syms p384GTab.tsym) size s := by
  refine gtab_of (gtab_mem_consts rfl) ?_ hp h
  rw [show (p384vx.combWords p384GTab).length = 1536 by rw [p384vx_combWords]; exact p384GW_length]
  decide

include hL

/-- What the points' code starts from. -/
theorem jw_start {s₀ s : State} {g : Reg → BitVec 64} (hp : VPre p384vx s₀) (h : Mid p384vx s₀ (s₀.gpr .rcx) g s)
    (hG : JointGTable p384vx publicJointAdxF p384GTab 1) (hc : BaseCfgOk p384vx) :
    JSt publicJointAdxF (s₀.gpr .rcx) (s₀.syms p384GTab.tsym) size (p384vx.sl U) (p384vx.sl V) (sv p384vx (s₀.gpr .rcx) s U)
      (sv p384vx (s₀.gpr .rcx) s V) (jointCombRow hc hL hG) (tmv Cv publicJointAdxF.K.M.n (s₀.gpr .rcx) s) s :=
  ⟨jointMid_field hc rfl (by decide +kernel) h, jointMid_generator hc hL hG rfl hp h, rfl, rfl, jw_gtab hp h⟩

include hI hO in
/-- The baseline's loop over the digits, from where the code in vectors leaves it. -/
theorem winOk_base {base T : Addr} {u v : Nat} {Q : Point Cv}
    {row : JointGeneratorRow publicJointF.K.M.n Cv (G Cv) (jointGTop publicJointF)} (hQ : onCurve Cv Q = true)
    (hu : u < 2 ^ Joint.sbits publicJointF) (hv : v < 2 ^ Joint.sbits publicJointF) :
    Fe48.X86_64.P384.WinOk publicJointF base T size u v Q row (Joint.window publicJointF (jointDouble publicJointF.K)) := by
  have hcc := p384v_ok hI
  have hc := hcc.toBaseCfgOk
  have hm : UnitMod p384v.C.p (2 ^ (64 * publicJointF.K.M.n)) := unitMod_pow_two hc.p_odd _
  have hone : publicJointF.K.one < p384v.C.p := Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne p384v.C.p))
  have honeval : toM p384v.C.p (2 ^ (64 * publicJointF.K.M.n)) publicJointF.K.one = 1 := toM_mont_one hc rfl
  exact Fe48.X86_64.P384.winOk_window joint_add_layout joint_init_layout hm hL (hcc.jdbl hL)
    (joint_doubler hcc hL) hone honeval hc.onG hQ
    (fun _ => ⟨hO, by decide, hcc.am3⟩) hu hv

include hI hO in
/-- Its timing. -/
theorem winCT_base {base T : Addr} {u v : Nat} {Q : Point Cv}
    {row : JointGeneratorRow publicJointF.K.M.n Cv (G Cv) (jointGTop publicJointF)} (hQ : onCurve Cv Q = true)
    (hu : u < 2 ^ Joint.sbits publicJointF) (hv : v < 2 ^ Joint.sbits publicJointF) :
    Fe48.X86_64.P384.WinCT publicJointF base T size u v Q row (Joint.window publicJointF (jointDouble publicJointF.K)) := by
  have hcc := p384v_ok hI
  have hc := hcc.toBaseCfgOk
  have hm : UnitMod p384v.C.p (2 ^ (64 * publicJointF.K.M.n)) := unitMod_pow_two hc.p_odd _
  have hone : publicJointF.K.one < p384v.C.p := Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne p384v.C.p))
  have honeval : toM p384v.C.p (2 ^ (64 * publicJointF.K.M.n)) publicJointF.K.one = 1 := toM_mont_one hc rfl
  have checks := joint_mul_checks
  exact Fe48.X86_64.P384.winCT_window joint_add_layout joint_init_layout hm hL (hcc.jdbl hL)
    (joint_doubler hcc hL) hone honeval hc.onG hQ
    (fun _ => ⟨hO, by decide, hcc.am3⟩) checks.cached checks.fixed checks.table checks.cache checks.seed checks.counter hu hv

include hT hI hO

/-- `R = [u]G + [v]Q` from the verifier's scalars. -/
theorem points384_ok {s₀ s : State} {g : Reg → BitVec 64} (hp : VPre p384vx s₀)
    (h : Mid p384vx s₀ (s₀.gpr .rcx) g s) {Q : Point p384vx.C} (hQ : onCurve p384vx.C Q = true)
    (hq : Rep p384vx.C (tmv p384vx.C p384vx.n (s₀.gpr .rcx) s (p384vx.sl PX))
      (tmv p384vx.C p384vx.n (s₀.gpr .rcx) s (p384vx.sl PY)) (tmv p384vx.C p384vx.n (s₀.gpr .rcx) s (p384vx.sl ONEP)) Q) :
    WP isa (points384VecI A).inline s (JointPointsPost p384vx s₀ s g Q) := by
  have hcc := p384vx_ok hI
  have hc := hcc.toBaseCfgOk
  have hG : JointGTable p384vx publicJointAdxF p384GTab 1 := .ofGTab rfl hT (by decide) (by decide) rfl rfl rfl
  have hm : UnitMod p384vx.C.p (2 ^ (64 * publicJointAdxF.K.M.n)) := unitMod_pow_two hc.p_odd _
  have r1 := Fe48.X86_64.P384.toM_ri hm (ri := rInv) (by decide +kernel)
  have r2 := ofNat_rinv (m := Spec.P384.p) (unitMod_pow_two (by decide +kernel) (64 * publicJointAdxF.K.M.n)) (ri := rInv) (by decide +kernel)
  have nlt : p384vx.C.n < 2 ^ Joint.sbits publicJointAdxF := n_ltJ hc rfl rfl
  have mp := mid_pt (j := publicJointAdxF) hc hL rfl h hq
  have st := jw_start hL hp h hG hc
  have iv := Ecdh.X86_64.P384.invSpecJO (p384x_ok hI) rfl nofun (base := s₀.gpr .rcx) (by decide +kernel)
  have ul := Nat.lt_trans h.u_lt nlt
  have vl := Nat.lt_trans h.v_lt nlt
  have hW := winOk_withAdx publicJointAdxF_false (base := s₀.gpr .rcx) (T := s₀.syms p384GTab.tsym) (size := size) (Q := Q)
    (win := Joint.window publicJointF (jointDouble publicJointF.K))
    (fun row hu hv => winOk_base hL hI hO hQ hu hv) (row := jointCombRow hc hL hG) ul vl
  refine WP.mono (Fe48.X86_64.P384.jwindow_ok (jw_lay hI) Ecdh.X86_64.P384.vW joint_adx_init_layout joint_adx_prep_layout hm hL
    hcc.am3 hO (by decide +kernel) (by decide +kernel) (by decide +kernel) r1 r2
    (by decide +kernel) (by decide +kernel) hW hc.onG hQ ul vl mp iv st) fun t ⟨ft, ut⟩ => ?_
  exact jfin_post hc rfl jw_frame h ft ut

/-- `jwindow` leaks only the public verification inputs. -/
theorem points384_relCT {s₀ t₀ : State} (ps : VPre p384vx s₀) (pt : VPre p384vx t₀)
    (pub : JointPublic p384vx p384GTab s₀ t₀) :
    RelCT isa (fun s t => (∃ g, Mid p384vx s₀ (s₀.gpr .rcx) g s) ∧ (∃ h, Mid p384vx t₀ (t₀.gpr .rcx) h t))
      (points384VecI A).inline (fun s t => X86_64.Taint.Agree (Taint.ofRegs [.rdi]) s t) := by
  intro s t ls lt s' t' ⟨⟨g, hs⟩, ⟨h, ht⟩⟩ es et
  have hcc := p384vx_ok hI
  have hc := hcc.toBaseCfgOk
  have hG : JointGTable p384vx publicJointAdxF p384GTab 1 := .ofGTab rfl hT (by decide) (by decide) rfl rfl rfl
  have hm : UnitMod p384vx.C.p (2 ^ (64 * publicJointAdxF.K.M.n)) := unitMod_pow_two hc.p_odd _
  have r1 := Fe48.X86_64.P384.toM_ri hm (ri := rInv) (by decide +kernel)
  have r2 := ofNat_rinv (m := Spec.P384.p) (unitMod_pow_two (by decide +kernel) (64 * publicJointAdxF.K.M.n)) (ri := rInv) (by decide +kernel)
  have nlt : p384vx.C.n < 2 ^ Joint.sbits publicJointAdxF := n_ltJ hc rfl rfl
  have base : s₀.gpr .rcx = t₀.gpr .rcx := pub.regs.rf.1 .rcx (by decide)
  have ht' : Mid p384vx t₀ (s₀.gpr .rcx) h t := by rw [base]; exact ht
  have fields := jointMid_field_pair (j := publicJointAdxF) hc rfl (by decide +kernel) pub hs ht'
  have one := (consts_tmv hc hs.fixed).2.2
  let Q := peerPt p384vx (s₀.mem (s₀.gpr .rdi) = 4) (keyX p384vx s₀) (keyY p384vx s₀)
  have hQ : onCurve p384vx.C Q = true := peerPt_onCurve hc _ _ _
  have rep : Rep p384vx.C (tmv p384vx.C p384vx.n (s₀.gpr .rcx) s (p384vx.sl PX))
      (tmv p384vx.C p384vx.n (s₀.gpr .rcx) s (p384vx.sl PY))
      (tmv p384vx.C p384vx.n (s₀.gpr .rcx) s (p384vx.sl ONEP)) Q := by
    rw [one]
    exact peerPt_rep hL _ _ _ hs.px hs.py
  have js := jw_start hL ps hs hG hc
  have u : sv p384vx (s₀.gpr .rcx) t U = sv p384vx (s₀.gpr .rcx) s U :=
    (mid_publicU ht').trans (pub.u.symm.trans (mid_publicU hs).symm)
  have v : sv p384vx (s₀.gpr .rcx) t V = sv p384vx (s₀.gpr .rcx) s V :=
    (mid_publicV ht').trans (pub.v.symm.trans (mid_publicV hs).symm)
  have genT : JointGenerator publicJointAdxF p384vx.C (s₀.gpr .rcx) (s₀.syms p384GTab.tsym) size (jointCombRow hc hL hG) t := by
    rw [base, pub.sym]
    exact jointMid_generator hc hL hG rfl pt ht
  have tabT : GTab publicJointAdxF (s₀.gpr .rcx) (s₀.syms p384GTab.tsym) size t := by
    rw [base, pub.sym]
    exact jw_gtab pt ht
  have mp := mid_pt (j := publicJointAdxF) hc hL rfl hs rep
  have iv := Ecdh.X86_64.P384.invSpecJO (p384x_ok hI) rfl nofun (base := s₀.gpr .rcx) (by decide +kernel)
  have ul := Nat.lt_trans hs.u_lt nlt
  have vl := Nat.lt_trans hs.v_lt nlt
  have hW := winCT_withAdx publicJointAdxF_false (base := s₀.gpr .rcx) (T := s₀.syms p384GTab.tsym) (size := size) (Q := Q)
    (win := Joint.window publicJointF (jointDouble publicJointF.K))
    (fun row hu hv => winCT_base hL hI hO hQ hu hv) (row := jointCombRow hc hL hG) ul vl
  obtain ⟨trace, post⟩ := Fe48.X86_64.P384.jwindow_relCT (jw_lay hI) Ecdh.X86_64.P384.vW joint_adx_init_layout joint_adx_prep_layout hm hL
    hcc.am3 hO (by decide +kernel) (by decide +kernel) r1 r2
    (by decide +kernel) (by decide +kernel) hQ jw_checks (fastGenerator16_adx_checks : JointPrepGChecks publicJointAdxF (p384vx.sl U))
    (fastPeer_adx_checks : JointPrepQChecks publicJointAdxF (p384vx.sl V)) hW mp iv _ _ _ _ _ _
    ⟨js, ⟨fields.2, genT, u, v, tabT⟩⟩ es et
  refine ⟨trace, Taint.agree_ofRegs fun r hr => ?_⟩
  rw [List.mem_singleton] at hr; subst hr
  exact post.1.trans post.2.symm

/-- The joint verifier with `jwindow` is constant time between runs from the same public inputs. -/
theorem jointVerify_p384_vec_public_ct :
    ConstantTime isa (VPre p384vx) (JointPublic p384vx p384GTab) (Impl.Ecdsa.Verify.X86_64.Cfg.jointVerifyU p384vx (points384VecI A) true).inline := by
  refine jointVerifyWith_ct_of_points (p384vx_ok hI) joint_adx_before_ct ?_ joint_adx_after_ct
  intro s₀ t₀ ps pt pub
  exact points384_relCT hL hT hI hO ps pt pub

/-- The joint verifier with `jwindow` meets the verifier's functional specification. -/
theorem jointVerify_p384_vec_ok {s : State} (hp : VPre p384vx s) :
    WP isa (Impl.Ecdsa.Verify.X86_64.Cfg.jointVerifyU p384vx (points384VecI A) true).inline s fun t =>
      (∀ r ∈ Cfg.saved.map Prod.fst, t.gpr r = s.gpr r) ∧ VPost p384vx s t := by
  refine jointVerifyWith_ok (p384vx_ok hI).toBaseCfgOk hL rfl (by decide +kernel) (by decide +kernel) hp ?_ true
  intro a g hM Q hQ hRep
  exact points384_ok hL hT hI hO hp hM hQ hRep

end

/-! ## `Verified` -/

open VG.Impl.Ecdsa.Verify.X86_64 (jointVerifyP384Ifma jointVerifyP384Avx2)

/-- `jointVerifyP384Ifma` without its displacements, as a literal of shared blocks. -/
def jointVerifyP384IfmaErased : Prog isa := Code.erase jointVerifyP384Ifma

materialize_shared jointVerifyP384IfmaErased

/-- `jointVerifyP384Avx2` without its displacements, as a literal of shared blocks. -/
def jointVerifyP384Avx2Erased : Prog isa := Code.erase jointVerifyP384Avx2

materialize_shared jointVerifyP384Avx2Erased

/-- The code the proofs run, with every call inlined. -/
abbrev jointVerifyP384VecF (A : Impl.Fe48.X86_64.Vec) : Prog isa :=
  Impl.Ecdsa.Verify.X86_64.Cfg.jointVerifyU p384vx (points384VecI A) true

/-- What the proof of `Verified` needs of a verifier's code. -/
structure VecCode (A : Impl.Fe48.X86_64.Vec) (core : Prog isa) : Prop where
  ok : core.InlineOkN 4 = true
  all : core.inlineAll = (jointVerifyP384VecF A).inline
  rsp : core.allInstrs (fun i => !Taint.clobbers i .rsp && !loadsMxcsr i) = true

theorem vecCode_ifma : VecCode .ifma jointVerifyP384Ifma where
  ok := Code.inlineOkN_of_erase (show jointVerifyP384IfmaErased.InlineOkN 4 = true by lit_decide)
  all := by kernel_rfl
  rsp := Code.rspMxcsr_of_erase (show jointVerifyP384IfmaErased.allInstrs _ = true by lit_decide)

theorem vecCode_avx2 : VecCode .avx2 jointVerifyP384Avx2 where
  ok := Code.inlineOkN_of_erase (show jointVerifyP384Avx2Erased.InlineOkN 4 = true by lit_decide)
  all := by kernel_rfl
  rsp := Code.rspMxcsr_of_erase (show jointVerifyP384Avx2Erased.allInstrs _ = true by lit_decide)

section
variable (hL : Law Spec.P384.curve)
    (hT : CombOkW Spec.P384.curve 9 1 Impl.P384.p384G9 Impl.P384.p384G9Start)
    (hI : InvSounds) (hO : PrimeOrder Spec.P384.curve)
include hL hT hI hO

theorem jointVerify_vec_ct :
    ConstantTime isa
      (Proof.Ecdsa.verifyContract Spec.Ecdsa.P384.inst (X86_64.abi.withConsts p384v.combConsts)).pre
      (Proof.Ecdsa.verifyContract Spec.Ecdsa.P384.inst (X86_64.abi.withConsts p384v.combConsts)).pub
      (jointVerifyP384VecF A).inline := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' pre₁ pre₂ pub e₁ e₂
  exact jointVerify_p384_vec_public_ct hL hT hI hO _ _ _ _ _ _
    (pre_of_x (implies.pre _ pre₁)) (pre_of_x (implies.pre _ pre₂))
    (show JointPublic p384vx p384GTab s₁ s₂ from { jointPublic_of_spec pub with }) e₁ e₂

theorem jointVerify_verified_vec {core : Prog isa} (h : VecCode A core) : Verified X86_64.target core
    (Proof.Ecdsa.verifyContract Spec.Ecdsa.P384.inst (X86_64.abi.withConsts p384v.combConsts) 32) :=
  Verified.of_inlineAll (k₀ := verifyK₀) h.ok (by decide)
    (fun s hs => by
      rw [h.all]
      exact verify_abi_of_wp (implies.pre _ hs) (jointVerify_p384_vec_ok hL hT hI hO (pre_of_x (implies.pre _ hs)))
        (by rw [← h.all]; exact Code.allInstrs_inlineAll h.rsp) (by rw [← h.all]; exact Code.noCalls_inlineAll h.ok))
    (by rw [h.all]; exact jointVerify_vec_ct hL hT hI hO) implies32
    (fun _ h => Sig.clearN_of_pre_consts (d := 3) h) (fun _ _ _ _ _ hp => hp)
    fun s₁ s₂ h₁ h₂ hp => (implies.pub s₁ s₂ (Sig.pre_stack0_le h₁) (Sig.pre_stack0_le h₂) hp).1

/-- `vg_ecdsa_p384_verify_ifma`, taking the hash function's output: `jointVerify_verified_vec`,
run on the `len` bytes of the hash (`verifyHash_verified_cons`). -/
theorem verifyHash_verified_ifma : Verified X86_64.target
    (Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P384.inst.curve.len false jointVerifyP384Ifma)
    (Spec.Ecdsa.P384.inst.verifyHashContract (X86_64.abi.withConsts p384v.combConsts) 120) :=
  Hash.verifyHash_verified_cons Proof.Ecdsa.Verify.p384_len (by decide) (jointVerify_verified_vec hL hT hI hO vecCode_ifma)
    (Code.all_of_spTest (by lit_decide)) (by lit_decide) (by taint_decide)
    (Hash.hashSat_cons (by decide) sat_spec32 (by decide) fun r hr => by
      simp only [satState, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact Region.disjoint_of_sep (by decide))

omit hL hT hI hO in
theorem verifyHashIfma_codeSp : (Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P384.inst.curve.len false jointVerifyP384Ifma).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `vg_ecdsa_p384_verify_ifma` as emitted (`Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashEvex`), its cleanup included,
meets its contract in constant time and returns without secret residue. -/
theorem verifyHashIfma_scrubbed :
    VerifiedScrubbed X86_64.target (Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashEvex Spec.Ecdsa.P384.inst.curve.len false Impl.Ecdsa.Verify.X86_64.jointVerifyP384Ifma 120)
      (Spec.Ecdsa.P384.verifyHashApi.contract (X86_64.abi.withConsts Impl.P384.X86_64.p384v.combConsts) 120) 32 :=
  X86_64.Scrub.verifiedScrubbedAll (api := Spec.Ecdsa.P384.verifyHashApi)
    { code := Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P384.inst.curve.len false jointVerifyP384Ifma
      stack := 120
      verified := verifyHash_verified_ifma hL hT hI hO
      spSafe := verifyHashIfma_codeSp } .evex (VG.Proof.EcKey.X86_64.Scrub.verifyHashOut_consts 120 Spec.Ecdsa.P384.inst Impl.P384.X86_64.p384v.combConsts)

omit hL hT hI hO in
theorem verifyHashIfma_spSafe : (Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashEvex Spec.Ecdsa.P384.inst.curve.len false Impl.Ecdsa.Verify.X86_64.jointVerifyP384Ifma 120).all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  X86_64.Scrub.scrubKs_spSafe verifyHashIfma_codeSp

/-- `vg_ecdsa_p384_verify_avx2`, taking the hash function's output: `jointVerify_verified_vec`,
run on the `len` bytes of the hash (`verifyHash_verified_cons`). -/
theorem verifyHash_verified_avx2 : Verified X86_64.target
    (Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P384.inst.curve.len false jointVerifyP384Avx2)
    (Spec.Ecdsa.P384.inst.verifyHashContract (X86_64.abi.withConsts p384v.combConsts) 120) :=
  Hash.verifyHash_verified_cons Proof.Ecdsa.Verify.p384_len (by decide) (jointVerify_verified_vec hL hT hI hO vecCode_avx2)
    (Code.all_of_spTest (by lit_decide)) (by lit_decide) (by taint_decide)
    (Hash.hashSat_cons (by decide) sat_spec32 (by decide) fun r hr => by
      simp only [satState, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact Region.disjoint_of_sep (by decide))

omit hL hT hI hO in
theorem verifyHashAvx2_codeSp : (Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P384.inst.curve.len false jointVerifyP384Avx2).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `vg_ecdsa_p384_verify_avx2` as emitted (`Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashAvx`), its cleanup included,
meets its contract in constant time and returns without secret residue. -/
theorem verifyHashAvx2_scrubbed :
    VerifiedScrubbed X86_64.target (Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashAvx Spec.Ecdsa.P384.inst.curve.len false Impl.Ecdsa.Verify.X86_64.jointVerifyP384Avx2 120)
      (Spec.Ecdsa.P384.verifyHashApi.contract (X86_64.abi.withConsts Impl.P384.X86_64.p384v.combConsts) 120) 32 :=
  X86_64.Scrub.verifiedScrubbedAll (api := Spec.Ecdsa.P384.verifyHashApi)
    { code := Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P384.inst.curve.len false jointVerifyP384Avx2
      stack := 120
      verified := verifyHash_verified_avx2 hL hT hI hO
      spSafe := verifyHashAvx2_codeSp } .avx (VG.Proof.EcKey.X86_64.Scrub.verifyHashOut_consts 120 Spec.Ecdsa.P384.inst Impl.P384.X86_64.p384v.combConsts)

omit hL hT hI hO in
theorem verifyHashAvx2_spSafe : (Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashAvx Spec.Ecdsa.P384.inst.curve.len false Impl.Ecdsa.Verify.X86_64.jointVerifyP384Avx2 120).all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  X86_64.Scrub.scrubKs_spSafe verifyHashAvx2_codeSp

end

end VG.Proof.Ecdsa.Verify.X86_64.P384
