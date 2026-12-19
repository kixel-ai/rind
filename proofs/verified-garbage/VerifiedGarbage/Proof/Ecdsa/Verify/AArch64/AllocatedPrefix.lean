module

public import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.Main
public import VerifiedGarbage.Proof.Weierstrass.AArch64.JacAddTiming
public import VerifiedGarbage.Impl.Ecdsa.Verify.AArch64.Allocated
import VerifiedGarbage.Proof.Ecdsa.Verify
import VerifiedGarbage.Proof.Ecdsa.AArch64.Stages
import VerifiedGarbage.Proof.Framework.AArch64.Inline
public import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.JacPrefix
public import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.P256Bounds
meta import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.JacPrefix
import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.JacChecks
meta import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.JacChecks
import VerifiedGarbage.Proof.Ecdsa.AArch64.Scalar
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.Scalar
import VerifiedGarbage.Proof.Ecdsa.AArch64.Flags
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.Flags
import VerifiedGarbage.Proof.Framework.AArch64.Syms
public import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.Front
public import VerifiedGarbage.Impl.Ecdsa.Verify.AArch64.Joint

/-! ### `Ecdsa.Verify.AArch64.GTable`, which this module and modules that import it used -/

section

/-! P-256 verification's precondition and public relation with its own table of `[m]G`,
`m = 1 … 256`, at `VG_P256_GTAB` (`P256Joint.p256v`), in place of the comb's. -/

@[expose] public section

namespace VG.Proof.Ecdsa.Verify.AArch64
open VG.Impl.Ecdsa.AArch64 VG.Impl.Ecdsa.Verify.AArch64

/-- `VPre p256` with the verifier's table. -/
abbrev VPreG := VPreT p256 P256Joint.p256v.tsym P256Joint.p256v.combWords

/-- `JacPublic p256` with the verifier's table. -/
abbrev JacPublicG := JacPublicT p256 P256Joint.p256v.tsym

end VG.Proof.Ecdsa.Verify.AArch64

end

end

/-! ### `Ecdsa.Verify.AArch64.AllocatedInput`, which only this module used -/

section

@[expose] public section

namespace VG.Proof.Ecdsa.Verify.AArch64

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.AArch64
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass.AArch64 VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.Ecdsa.AArch64 VG.Proof.Ecdh.AArch64
open VG.Impl.Ecdh.AArch64 (PX PY)
open VG.Impl.Ecdsa.Verify.AArch64 (SM' EM' RM' UM VM U V)

variable {c : Cfg}

/-- Values initialized immediately before inversion of the public signature. -/
structure InverseInput (c : Cfg) (s₀ : State) (base : Addr) (s : State) : Prop where
  scr : Scr s base size
  mod : ModOkA c.MN' size c.C.n s.mem base
  lt : wordsVal s.mem base (c.sl KM) c.n<c.C.n
  val : toM c.C.n (2^(64*c.n)) (wordsVal s.mem base (c.sl KM) c.n)=Fin.ofNat c.C.n (sigS c s₀)

theorem scalarInput_ok (hc : CfgOk c) {s₀ : State} {base : Addr} {g : Reg → BitVec 64} {s : State}
    (hF : Front c s₀ base g s) :
    WP isa (.seq (Impl.Ecdsa.Verify.AArch64.Cfg.scalars c) (.block [])) s (InverseInput c s₀ base) := by
  have h0 := hc.n0
  have h7 := hc.n10
  have hn := hF.scr.nowrap
  have hnR := unitMod_pow_two hc.n_odd (64 * c.n)
  have hn3 := hc.n_ge
  have F := hF.fixed
  have hf : c.sl FLAG + 8 ≤ size := by have := sl_le c h7 (i := FLAG) (by decide); omega_using [h0, this]
  have hr2lt : ∀ {m : Mem}, wordsVal m base (c.sl R2N) c.n = 2 ^ (64 * c.n) * 2 ^ (64 * c.n) % c.C.n →
      wordsVal m base (c.sl R2N) c.n < c.C.n := fun h => by rw [h]; exact Nat.mod_lt _ (by omega_using [hn3])
  rw [scalars_eq]
  -- The checks.
  refine WP.seq (WP.seq ?_)
  rw [WP.block_append_iff]
  refine WP.mono_syms (checkRange_ok c hF.scr h0 (sl_le c h7 (i := K) (by decide)) (sl_le c h7 (i := MN) (by decide))
    hf (sl_mod8 c K) (sl_mod8 c MN) (sl_mod8 c FLAG)) fun s₁ ⟨_, k₁, O₁⟩ _ => ?_
  have hs₁ := hF.scr.of_keepRegs k₁ (by decide)
  have v₁ : ∀ {i}, i < 45 → i ≠ FLAG → sv c base s₁ i = sv c base s i := fun hi hf =>
    sv_flag O₁ h0 h7 hn hi hf
  refine WP.mono_syms (checkRange_ok c hs₁ h0 (sl_le c h7 (i := PT) (by decide)) (sl_le c h7 (i := MN) (by decide))
    hf (sl_mod8 c PT) (sl_mod8 c MN) (sl_mod8 c FLAG)) fun s₂ ⟨_, k₂, O₂⟩ _ => ?_
  have hs₂ := hs₁.of_keepRegs k₂ (by decide)
  have v₂ : ∀ {i}, i < 45 → i ≠ FLAG → sv c base s₂ i = sv c base s i := fun hi hf =>
    (sv_flag O₂ h0 h7 hn hi hf).trans (v₁ hi hf)
  have U₂ : Unch base [(c.sl FLAG, 8)] s.mem s₂.mem := by
    have := O₁.unch.trans O₂.unch
    exact this.mono fun w hw => by simpa using hw
  have F₂ := F.unch h7 hn fixedOk_flag U₂
  -- `s R mod n`.
  refine WP.mono_syms (mulN_ok hc hs₂ (modN_of hc F₂.mn) (o := SM') (a := PT) (b := R2N) (by decide) (by decide)
    (by decide) (hr2lt F₂.r2n) (by decide)) fun s₃ ⟨hs₃, M₃, _, _, _, _, _, lt₃, e₃⟩ _ => ?_
  have sm₃ : toM c.C.n (2 ^ (64 * c.n)) (sv c base s₃ SM') = Fin.ofNat c.C.n (sigS c s₀) := by
    rw [toM_r2 hnR (by rw [e₃, show sv c base s₂ R2N = _ from F₂.r2n]), v₂ (by decide) (by decide), hF.pt]
  exact WP.block_nil ⟨hs₃,M₃,lt₃,sm₃⟩

def beforeInverse (c : Cfg) : Prog isa :=
  .seq (.block (Impl.Ecdsa.Verify.AArch64.Cfg.args c)) <|
  .seq (Impl.Ecdh.AArch64.Cfg.prefixWith c (some D)) <|
  .seq (.block (Impl.Ecdsa.Verify.AArch64.Cfg.loadS c)) <|
  .seq (.block (Impl.Ecdh.AArch64.Cfg.peer c)) <|
  .seq (Impl.Ecdh.AArch64.Cfg.validate c) <|
  .seq (Impl.Ecdsa.Verify.AArch64.Cfg.scalars c) (.block [])

theorem beforeInverse_ok (hc : CfgOk c) {ts : String} {ws : List (BitVec 64)} {s₀ : State}
    (hp : VPreT c ts ws s₀) :
    WP isa (beforeInverse c) s₀ (InverseInput c s₀ (s₀.gpr .x3)) := by
  exact front_ok hc hp.front fun _ _ _ hf => scalarInput_ok hc hf

theorem beforeInverse_ct : ConstantTime isa (fun _ => True)
    (AArch64.Taint.Agree (Taint.ofRegs [.x0,.x1,.x2,.x3])) (beforeInverse p256) := by
  jac_reg_ct [.x0,.x1,.x2,.x3]

theorem InverseInput.eq {s₀ t₀ s t : State} {base : Addr}
    (hc : CfgOk c) {ts : String} (hp : JacPublicT c ts s₀ t₀)
    (hs : InverseInput c s₀ base s) (ht : InverseInput c t₀ base t) :
    wordsVal s.mem base (c.sl KM) c.n=wordsVal t.mem base (c.sl KM) c.n := by
  have he := hs.val.trans ((congrArg (Fin.ofNat c.C.n) hp.signature.2).trans ht.val.symm)
  have hu := mul_rinv (unitMod_pow_two hc.n_odd (64*c.n))
  have hf : Fin.ofNat c.C.n (wordsVal s.mem base (c.sl KM) c.n)=
      Fin.ofNat c.C.n (wordsVal t.mem base (c.sl KM) c.n) := by
    unfold toM at he
    grind
  have hv := congrArg Fin.val hf
  simpa only [Fin.val_ofNat,Nat.mod_eq_of_lt hs.lt,Nat.mod_eq_of_lt ht.lt] using hv

end VG.Proof.Ecdsa.Verify.AArch64

end

end

/-! ## `JointMain` -/

@[expose] public section

section

/-! The Jacobian verifier satisfies the existing complete verification postcondition. -/
namespace VG.Proof.Ecdsa.Verify.AArch64

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.AArch64
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass.AArch64 VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.Ecdsa.AArch64 VG.Proof.Ecdh.AArch64
open VG.Impl.Ecdh.AArch64 (PX PY)
open VG.Impl.Ecdsa.Verify.AArch64 (U V)

variable {c : Cfg}

/-- Any proven joint multiplication can feed the unchanged verifier prefix and final check. -/
theorem verify_of_joint (hc : CfgOk c) {ts : String} {ws : List (BitVec 64)} (hC : Law c.C) (points program : Prog isa)
    (heq : program =
      .seq (.block (Impl.Ecdsa.Verify.AArch64.Cfg.args c)) (.seq (.seq (c.setupP (some D))
      (.seq (bits (c.sl K) (bitsAt c.n 0) (8*c.n)) (.block [])))
      (.seq (.block (Impl.Ecdsa.Verify.AArch64.Cfg.loadS c)) (.seq (.block (Impl.Ecdh.AArch64.Cfg.peer c))
      (.seq (Impl.Ecdh.AArch64.Cfg.validate c) (.seq (Impl.Ecdsa.Verify.AArch64.Cfg.scalars c)
      (.seq c.nPow (.seq (Impl.Ecdsa.Verify.AArch64.Cfg.uv c)
      (.seq points (Impl.Ecdsa.Verify.AArch64.Cfg.tail c))))))))))
    (hpoints : ∀ {s₀ : State} {base : Addr} {g : Reg → BitVec 64} {s : State},
      Mid c s₀ base g s → TblPreW ws s₀ (s₀.syms ts) base →
      ∀ {P : Point c.C},onCurve c.C P=true →
      Rep c.C (tmv c.C c.n base s (c.sl PX)) (tmv c.C c.n base s (c.sl PY))
        (tmv c.C c.n base s (c.sl ONEP)) P →
      WP isa points s fun t => FinalState c s₀ base g t ∧
        Rep c.C (tmv c.C c.n base t (c.sl RX)) (tmv c.C c.n base t (c.sl RY))
          (tmv c.C c.n base t (c.sl RZ))
          (add (mul (sv c base s U) (G c.C)) (mul (sv c base s V) P)))
    {s₀ : State} (hp : VPreT c ts ws s₀) :
    WP isa program s₀ fun s' =>
      (∀ r∈Cfg.saved.map Prod.fst,s'.gpr r=s₀.gpr r) ∧ VPost c s₀ s' := by
  have hpR := unitMod_pow_two hc.p_odd (64 * c.n)
  rw [heq]
  refine front_ok hc hp.front fun g s₁ hg hF => mid_ok hc hF fun s₂ hM => ?_
  have F₂ := hM.fixed
  have h1 := onep_tmv hc F₂
  -- The point the window method multiplies.
  let P := peerPt c (s₀.mem (s₀.gpr .x0) = 4) (keyX c s₀) (keyY c s₀)
  have hPc : onCurve c.C P = true := peerPt_onCurve hc _ _ _
  have hQ : Rep c.C (tmv c.C c.n (s₀.gpr .x3) s₂ (c.sl PX)) (tmv c.C c.n (s₀.gpr .x3) s₂ (c.sl PY))
      (tmv c.C c.n (s₀.gpr .x3) s₂ (c.sl ONEP)) P := by
    rw [h1]
    exact peerPt_rep hC _ _ _ hM.px hM.py
  refine WP.seq (WP.mono (hpoints hM hp.tbl hPc hQ) fun s₃ ⟨hP,hR⟩ => ?_)
  refine WP.mono (tail_dispatch_ok hc hC hP) fun s' ⟨saved,xo,hxo,hx,ret⟩ =>
    ⟨fun r hr => (saved r hr).trans (hg r hr),?_⟩
  -- The arguments as the specification reads them.
  have hlen : (Spec.Ecdsa.bytesAt s₀.mem (s₀.gpr .x0) (1 + 2 * c.C.len)).length = 2 * c.C.len + 1 := by
    rw [length_bytesAt]; omega_using []
  have hb0 : (Spec.Ecdsa.bytesAt s₀.mem (s₀.gpr .x0) (1 + 2 * c.C.len)).head? = some (s₀.mem (s₀.gpr .x0)) := by
    rw [peer_bytes]; rfl
  have hxv : ofBytes (((Spec.Ecdsa.bytesAt s₀.mem (s₀.gpr .x0) (1 + 2 * c.C.len)).drop 1).take c.C.len) =
      keyX c s₀ := by
    rw [peer_bytes, List.drop_one, List.tail_cons, List.take_left' (length_bytesAt _ _ _)]
  have hyv : ofBytes ((Spec.Ecdsa.bytesAt s₀.mem (s₀.gpr .x0) (1 + 2 * c.C.len)).drop (c.C.len + 1)) =
      keyY c s₀ := by
    rw [peer_bytes, List.drop_succ_cons, List.drop_left' (length_bytesAt _ _ _)]
  have hP' : ∀ h : Ecdh.Valid c.C (s₀.mem (s₀.gpr .x0)) (keyX c s₀) (keyY c s₀),
      P = .affine ⟨_, h.2.1⟩ ⟨_, h.2.2.1⟩ := fun h => by
    show peerPt c _ _ _ = _
    unfold peerPt; rw [dite_eq_left ⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2⟩]
  have h16 : 2 * c.C.len = c.C.len + c.C.len := by omega_using []
  have hr : ofBytes ((Spec.Ecdsa.bytesAt s₀.mem (s₀.gpr .x2) (2 * c.C.len)).take c.C.len) = sigR c s₀ := by
    rw [h16, bytesAt_add, List.take_left' (length_bytesAt _ _ _)]
  have hs : ofBytes ((Spec.Ecdsa.bytesAt s₀.mem (s₀.gpr .x2) (2 * c.C.len)).drop c.C.len) = sigS c s₀ := by
    rw [h16, bytesAt_add, List.drop_left' (length_bytesAt _ _ _)]
  have hspec := Proof.Ecdsa.verify_eq hC hlen hb0 hxv hyv hP' hr hs hM.u_lt hM.v_lt hM.u hM.v hR hxo hx
  -- The conditions.
  have hz := not_congr (toM_eq_zero_iff hpR hP.rz_lt)
  have hiff : (Ecdh.Valid c.C (s₀.mem (s₀.gpr .x0)) (keyX c s₀) (keyY c s₀) ∧
      (1 ≤ sigR c s₀ ∧ sigR c s₀ < c.C.n) ∧ (1 ≤ sigS c s₀ ∧ sigS c s₀ < c.C.n) ∧
      tmv c.C c.n (s₀.gpr .x3) s₃ (c.sl RZ) ≠ 0 ∧ Fin.ofNat c.C.n xo = Fin.ofNat c.C.n (sigR c s₀)) ↔
      ((KeyOk c s₀ ∧ (0 < sigR c s₀ ∧ sigR c s₀ < c.C.n) ∧ (0 < sigS c s₀ ∧ sigS c s₀ < c.C.n)) ∧
        sv c (s₀.gpr .x3) s₃ RZ ≠ 0 ∧ Fin.ofNat c.C.n xo = Fin.ofNat c.C.n (sigR c s₀)) := by
    constructor
    · rintro ⟨⟨h4, hx, hy, hcv⟩, hr, hs, hZ, he⟩
      exact ⟨⟨⟨⟨⟨h4, hx⟩, hy⟩, hcv⟩, hr, hs⟩, hz.mp hZ, he⟩
    · rintro ⟨⟨⟨⟨⟨h4, hx⟩, hy⟩, hcv⟩, hr, hs⟩, hZ, he⟩
      exact ⟨⟨h4, hx, hy, hcv⟩, hr, hs, hz.mpr hZ, he⟩
  unfold VPost
  rw [hashToInt_eq c, hspec, ret]
  by_cases h : (KeyOk c s₀ ∧ (0 < sigR c s₀ ∧ sigR c s₀ < c.C.n) ∧ (0 < sigS c s₀ ∧ sigS c s₀ < c.C.n)) ∧
      sv c (s₀.gpr .x3) s₃ RZ ≠ 0 ∧ Fin.ofNat c.C.n xo = Fin.ofNat c.C.n (sigR c s₀)
  · rw [ite_eq_left (decide_eq_true (hiff.mpr h)), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (hiff.mp (of_decide_eq_true h'))), ite_eq_right h]

end VG.Proof.Ecdsa.Verify.AArch64

end

/-! ## `JointPrefix` -/

section

namespace VG.Proof.Ecdsa.Verify.AArch64
open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.AArch64 VG.Proof.Mont.AArch64 VG.Proof.Mont
open VG.Proof.Weierstrass.AArch64 VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.Ecdsa.AArch64 VG.Proof.Ecdh.AArch64

/-- The unchanged verifier prefix, ending immediately after the two public scalars. -/
def jointPrefix (c : Cfg) : Prog isa :=
  .seq (.block (Impl.Ecdsa.Verify.AArch64.Cfg.args c)) <|
  .seq (Impl.Ecdh.AArch64.Cfg.prefixWith c (some D)) <|
  .seq (.block (Impl.Ecdsa.Verify.AArch64.Cfg.loadS c)) <|
  .seq (.block (Impl.Ecdh.AArch64.Cfg.peer c)) <|
  .seq (Impl.Ecdh.AArch64.Cfg.validate c) <|
  .seq (Impl.Ecdsa.Verify.AArch64.Cfg.scalars c) <| .seq c.nPow <|
  .seq (Impl.Ecdsa.Verify.AArch64.Cfg.uv c) (.block [])

theorem jointPrefix_ok {c : Cfg} (hc : CfgOk c) {ts : String} {ws : List (BitVec 64)} {s₀ : State}
    (hp : VPreT c ts ws s₀) :
    WP isa (jointPrefix c) s₀ fun t => ∃ g,Mid c s₀ (s₀.gpr .x3) g t := by
  refine front_ok hc hp.front fun g s₁ _ hF => mid_ok hc hF fun s₂ hM => ?_
  exact WP.block_nil ⟨g,hM⟩

/-- At the joint multiplication boundary, public inputs determine both initialized states. -/
def JointBoundaryT (c : Cfg) (tsym : String) (s₀ t₀ : State) (s t : State) : Prop :=
  JacPublicT c tsym s₀ t₀ ∧ (∃ g,Mid c s₀ (s₀.gpr .x3) g s) ∧
    (∃ g,Mid c t₀ (s₀.gpr .x3) g t) ∧ s.sp=t.sp

/-- `JointBoundaryT` with the comb's tables. -/
abbrev JointBoundary (c : Cfg) := JointBoundaryT c c.tsym

/-- `JointBoundaryG` with the verifier's table (`JacPublicG`). -/
abbrev JointBoundaryG := JointBoundaryT p256 Impl.Ecdsa.Verify.AArch64.P256Joint.p256v.tsym

/-- A verifier that computes the sum by `points`. -/
abbrev withPoints (c : Cfg) (points : Prog isa) : Prog isa :=
  .seq (.block (Impl.Ecdsa.Verify.AArch64.Cfg.args c)) <| .seq (Impl.Ecdh.AArch64.Cfg.prefixWith c (some Impl.Ecdsa.AArch64.D)) <|
  .seq (.block (Impl.Ecdsa.Verify.AArch64.Cfg.loadS c)) <| .seq (.block (Impl.Ecdh.AArch64.Cfg.peer c)) <|
  .seq (Impl.Ecdh.AArch64.Cfg.validate c) <| .seq (Impl.Ecdsa.Verify.AArch64.Cfg.scalars c) <|
  .seq c.nPow <| .seq (Impl.Ecdsa.Verify.AArch64.Cfg.uv c) <| .seq points (Impl.Ecdsa.Verify.AArch64.Cfg.tail c)

theorem withPoints_cut {c : Cfg} {points : Prog isa} {s s' : State} {t : List Leak}
    (he : Exec isa (withPoints c points) s t s') :
    ∃ a b tp tq tt,Exec isa (jointPrefix c) s tp a ∧
      Exec isa points a tq b ∧
      Exec isa (Impl.Ecdsa.Verify.AArch64.Cfg.tail c) b tt s' ∧ t=tp++tq++tt := by
  cases he with
  | seq e0 e => cases e with
    | seq e1 e => cases e with
      | seq e2 e => cases e with
        | seq e3 e => cases e with
          | seq e4 e => cases e with
            | seq e5 e => cases e with
              | seq e6 e => cases e with
                | seq e7 e => cases e with
                  | seq ep et =>
                    have nil : ∀ a : State,Exec isa (.block []) a [] a := fun _ => .block rfl
                    have pre := Exec.seq e0 (.seq e1 (.seq e2 (.seq e3 (.seq e4
                      (.seq e5 (.seq e6 (.seq e7 (nil _))))))))
                    exact ⟨_,_,_,_,_,pre,ep,et,by simp only [List.append_nil,List.append_assoc]⟩

/-- Its leakage, from that of the sum between two states that the public inputs determine. -/
theorem ct_of_points {c : Cfg} (hc : CfgOk c) {ts : String} {ws : List (BitVec 64)} {points program : Prog isa} (heq : program = withPoints c points)
    (hbefore : ConstantTime isa (fun _ => True) (AArch64.Taint.Agree (Taint.ofRegs [.x0, .x1, .x2, .x3])) (jointPrefix c))
    (hpoints : ∀ s₀ t₀, VPreT c ts ws s₀ → VPreT c ts ws t₀ → RelCT isa (JointBoundaryT c ts s₀ t₀) points (AArch64.Taint.Agree (Taint.ofRegs [.x0])))
    (htail : FieldCT (Impl.Ecdsa.Verify.AArch64.Cfg.tail c)) : ConstantTime isa (VPreT c ts ws) (JacPublicT c ts) program := by
  subst heq
  intro s₁ s₂ t₁ t₂ s₁' s₂' pre₁ pre₂ pub e₁ e₂
  obtain ⟨a₁, b₁, tp₁, tq₁, tt₁, ep₁, eq₁, et₁, h₁⟩ := withPoints_cut e₁
  obtain ⟨a₂, b₂, tp₂, tq₂, tt₂, ep₂, eq₂, et₂, h₂⟩ := withPoints_cut e₂
  have ht := hbefore _ _ _ _ _ _ trivial trivial pub.ptrs ep₁ ep₂
  obtain ⟨_, _, wp₁, m₁⟩ := jointPrefix_ok hc pre₁
  obtain ⟨_, _, wp₂, m₂⟩ := jointPrefix_ok hc pre₂
  obtain ⟨_, rfl⟩ := Exec.det ep₁ wp₁
  obtain ⟨_, rfl⟩ := Exec.det ep₂ wp₂
  have base : s₁.gpr .x3 = s₂.gpr .x3 := pub.ptrs.2 .x3 (by decide)
  have sp : a₁.sp = a₂.sp := (Exec.rdwr ep₁).2.2.trans (pub.ptrs.1.trans (Exec.rdwr ep₂).2.2.symm)
  obtain ⟨hq, tailpub⟩ := hpoints s₁ s₂ pre₁ pre₂ _ _ _ _ _ _ ⟨pub, m₁, by rw [base]; exact m₂, sp⟩ eq₁ eq₂
  rw [h₁, h₂, ht, hq, htail _ _ _ _ _ _ trivial trivial tailpub et₁ et₂]

end VG.Proof.Ecdsa.Verify.AArch64

end

/-! ## `AllocatedPrefix` -/

section

namespace VG.Proof.Ecdsa.Verify.AArch64
open VG VG.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Ecdsa.Verify.AArch64
open VG.Proof.Ecdsa.AArch64 VG.Proof.Weierstrass.AArch64

/-- Public scalar values and stack address at the variable-time inverse boundary. -/
def InversePair (s₀ t₀ : State) (s t : State) : Prop :=
  InverseInput p256 s₀ (s₀.gpr .x3) s ∧
  InverseInput p256 t₀ (s₀.gpr .x3) t ∧ s.sp=t.sp

def allocatedPrefix : Prog isa :=
  .seq (.block (Cfg.args p256)) <|
  .seq (VG.Impl.Ecdh.AArch64.Cfg.prefixWith p256 (some D)) <|
  .seq (.block (Cfg.loadS p256)) <|
  .seq (.block (VG.Impl.Ecdh.AArch64.Cfg.peer p256)) <|
  .seq (VG.Impl.Ecdh.AArch64.Cfg.validate p256) <|
  .seq (Cfg.scalars p256) <| .seq P256Allocated.inverse <|
  .seq (Cfg.uv p256) (.block [])

theorem allocatedPrefix_cut {s s' : State} {trace : List Leak}
    (he : Exec isa allocatedPrefix s trace s') :
    ∃ a b tp ti tu,Exec isa (beforeInverse p256) s tp a ∧
      Exec isa P256Allocated.inverse a ti b ∧
      Exec isa (Cfg.uv p256) b tu s' ∧ trace=tp++ti++tu := by
  cases he with
  | seq e0 e => cases e with
    | seq e1 e => cases e with
      | seq e2 e => cases e with
        | seq e3 e => cases e with
          | seq e4 e => cases e with
            | seq e5 e => cases e with
              | seq ei e => cases e with
                | seq eu en =>
                  cases en
                  rename_i hn
                  cases hn
                  have nil : ∀ a : State,Exec isa (.block []) a [] a := fun _ => .block rfl
                  have pre := Exec.seq e0 (.seq e1 (.seq e2 (.seq e3 (.seq e4 (.seq e5 (nil _))))))
                  exact ⟨_,_,_,_,_,pre,ei,eu,by simp only [List.append_nil,List.append_assoc]⟩

theorem allocatedPrefix_ct (hc : CfgOk p256)
    (hinv : ∀ s₀ t₀,JacPublicG s₀ t₀ →
      RelCT isa (InversePair s₀ t₀) P256Allocated.inverse
        (AArch64.Taint.Agree (Taint.ofRegs [.x0])))
    (huv : FieldCT (Cfg.uv p256)) :
    ConstantTime isa (VPreG) (JacPublicG) allocatedPrefix := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' pre₁ pre₂ pub e₁ e₂
  obtain ⟨a₁,b₁,tp₁,ti₁,tu₁,ep₁,ei₁,eu₁,h₁⟩ := allocatedPrefix_cut e₁
  obtain ⟨a₂,b₂,tp₂,ti₂,tu₂,ep₂,ei₂,eu₂,h₂⟩ := allocatedPrefix_cut e₂
  have hp := beforeInverse_ct _ _ _ _ _ _ trivial trivial pub.ptrs ep₁ ep₂
  obtain ⟨_,_,wp₁,m₁⟩ := beforeInverse_ok hc pre₁
  obtain ⟨_,_,wp₂,m₂⟩ := beforeInverse_ok hc pre₂
  obtain ⟨_,rfl⟩ := Exec.det ep₁ wp₁
  obtain ⟨_,rfl⟩ := Exec.det ep₂ wp₂
  have base : s₁.gpr .x3=s₂.gpr .x3 := pub.ptrs.2 .x3 (by decide)
  have sp : a₁.sp=a₂.sp := (Exec.rdwr ep₁).2.2.trans
    (pub.ptrs.1.trans (Exec.rdwr ep₂).2.2.symm)
  have pair : InversePair s₁ s₂ a₁ a₂ := by
    refine ⟨m₁,?_,sp⟩
    rw [base]; exact m₂
  obtain ⟨hi,uvpub⟩ := hinv s₁ s₂ pub _ _ _ _ _ _ pair ei₁ ei₂
  have hu := huv _ _ _ _ _ _ trivial trivial uvpub eu₁ eu₂
  rw [h₁,h₂,hp,hi,hu]

theorem allocatedVerify_cut {s s' : State} {t : List Leak}
    (he : Exec isa Impl.Ecdsa.Verify.AArch64.P256Allocated.verify s t s') :
    ∃ a b tp tq tt,Exec isa allocatedPrefix s tp a ∧
      Exec isa Impl.Ecdsa.Verify.AArch64.P256Allocated.points a tq b ∧
      Exec isa (Impl.Ecdsa.Verify.AArch64.Cfg.tail p256) b tt s' ∧ t=tp++tq++tt := by
  cases he with
  | seq e0 e => cases e with
    | seq e1 e => cases e with
      | seq e2 e => cases e with
        | seq e3 e => cases e with
          | seq e4 e => cases e with
            | seq e5 e => cases e with
              | seq e6 e => cases e with
                | seq e7 e => cases e with
                  | seq ep et =>
                    have nil : ∀ a : State,Exec isa (.block []) a [] a := fun _ => .block rfl
                    have pre := Exec.seq e0 (.seq e1 (.seq e2 (.seq e3 (.seq e4
                      (.seq e5 (.seq e6 (.seq e7 (nil _))))))))
                    exact ⟨_,_,_,_,_,pre,ep,et,by simp only [List.append_nil,List.append_assoc]⟩

/-- The new points stage has the same public leakage boundary as the original verifier. -/
theorem allocatedVerify_ct_of_points
    (hprefix : ∀ s,VPreG s → WP isa allocatedPrefix s fun t => ∃ g,Mid p256 s (s.gpr .x3) g t)
    (hbefore : ConstantTime isa (VPreG)
      (JacPublicG) allocatedPrefix)
    (hpoints : ∀ s₀ t₀,VPreG s₀ → VPreG t₀ →
      RelCT isa (JointBoundaryG s₀ t₀) Impl.Ecdsa.Verify.AArch64.P256Allocated.points
        (AArch64.Taint.Agree (Taint.ofRegs [.x0])))
    (htail : FieldCT (Impl.Ecdsa.Verify.AArch64.Cfg.tail p256)) :
    ConstantTime isa (VPreG) (JacPublicG) Impl.Ecdsa.Verify.AArch64.P256Allocated.verify := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' pre₁ pre₂ pub e₁ e₂
  obtain ⟨a₁,b₁,tp₁,tq₁,tt₁,ep₁,eq₁,et₁,h₁⟩ := allocatedVerify_cut e₁
  obtain ⟨a₂,b₂,tp₂,tq₂,tt₂,ep₂,eq₂,et₂,h₂⟩ := allocatedVerify_cut e₂
  have ht := hbefore _ _ _ _ _ _ pre₁ pre₂ pub ep₁ ep₂
  obtain ⟨_,_,wp₁,m₁⟩ := hprefix _ pre₁
  obtain ⟨_,_,wp₂,m₂⟩ := hprefix _ pre₂
  obtain ⟨_,rfl⟩ := Exec.det ep₁ wp₁
  obtain ⟨_,rfl⟩ := Exec.det ep₂ wp₂
  have base : s₁.gpr .x3=s₂.gpr .x3 := pub.ptrs.2 .x3 (by decide)
  have sp : a₁.sp=a₂.sp := (Exec.rdwr ep₁).2.2.trans
    (pub.ptrs.1.trans (Exec.rdwr ep₂).2.2.symm)
  have boundary : JointBoundaryG s₁ s₂ a₁ a₂ := by
    refine ⟨pub,m₁,?_,sp⟩
    rw [base]; exact m₂
  obtain ⟨hq,tailpub⟩ := hpoints s₁ s₂ pre₁ pre₂ _ _ _ _ _ _ boundary eq₁ eq₂
  have hf := htail _ _ _ _ _ _ trivial trivial tailpub et₁ et₂
  rw [h₁,h₂,ht,hq,hf]


end VG.Proof.Ecdsa.Verify.AArch64

end
