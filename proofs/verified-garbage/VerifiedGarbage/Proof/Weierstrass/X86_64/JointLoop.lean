module

import VerifiedGarbage.Proof.Weierstrass.X86_64.JointFixedDigit
import VerifiedGarbage.Proof.Weierstrass.X86_64.Loop
public import VerifiedGarbage.Proof.Weierstrass.JacMul
public import VerifiedGarbage.Proof.Weierstrass.Joint
public import VerifiedGarbage.Proof.Weierstrass.X86_64.JointCachedDigit
public import VerifiedGarbage.Proof.Weierstrass.X86_64.JointGenerator
import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombDigit
import VerifiedGarbage.Proof.Weierstrass.X86_64.JacState
import VerifiedGarbage.Proof.Weierstrass.X86_64.Unch
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.X86_64.Syms
public import VerifiedGarbage.Impl.Weierstrass.X86_64.Joint
public import VerifiedGarbage.Proof.Framework.RelCT
public import VerifiedGarbage.Proof.Framework.Omega
public import VerifiedGarbage.Proof.Framework.X86_64.CallInline

/-! ### `Weierstrass.X86_64.JointLoopTiming`, which this module and modules that import it used -/

section

/-! Paired countdown loops use the final `test rbx, rbx` in each step. -/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64
open VG VG.X86_64 VG.Impl.Weierstrass.X86_64

theorem joint_top_peel {c : Joint.Cfg} (h : c.peel=true) : Joint.top c=64*c.K.M.n := by
  simp only [Joint.top,h,ite_true]

theorem joint_top_guard {c : Joint.Cfg} (h : c.peel=false) : Joint.top c=Joint.sbits c+1 := by
  simp only [Joint.top,h,Bool.false_eq_true,ite_false]

theorem joint_top_le (c : Joint.Cfg) : Joint.sbits c≤64*c.K.M.n ∧ Joint.top c≤64*c.K.M.n+1 := by
  unfold Joint.top Joint.sbits; split <;> omega_using []

theorem joint_top_pos {c : Joint.Cfg} (hn : 0<c.K.M.n) : 0<Joint.top c := by
  unfold Joint.top; split <;> omega_using [hn]

theorem joint_sbits_lt {c : Joint.Cfg} {u : Nat} (h : u<2^(Joint.sbits c)) : u<2^(64*c.K.M.n) :=
  Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (joint_top_le c).1)

theorem jointLoop_relCT {c : Joint.Cfg} {double : Prog isa} (hn : 0<c.K.M.n)
    (R : Nat → State → State → Prop)
    (step : ∀ j,j<Joint.top c → RelCT isa (R (j+1)) (Joint.step c double).inline (fun s t =>
      R j s t ∧ s.zf=some (decide (j=0)) ∧ t.zf=some (decide (j=0)))) :
    RelCT isa (R (Joint.top c)) (Code.loop (Joint.step c double) .ne).inline (R 0) := by
  have ht := joint_top_pos hn
  let I := fun j s t => 1≤j ∧ j≤Joint.top c ∧ R j s t
  have hs : ∀ j,RelCT isa (I j) (Joint.step c double).inline (fun s t =>
      eval .ne s=eval .ne t ∧ (eval .ne s=some false → R 0 s t) ∧
      (eval .ne s=some true → ∃ n<j,I n s t)) := by
    intro j
    by_cases hj : 1≤j
    · by_cases hb : j≤Joint.top c
      · refine (step (j-1) (by omega_using [hj, hb])).mono
          (P':=I j) (fun _ _ h => by simpa only [Nat.sub_add_cancel hj] using h.2.2) ?_
        intro s t ⟨hp,sz,tz⟩
        have se : eval .ne s=some (!decide (j-1=0)) := by change s.zf.map (!·)=_; rw [sz]; rfl
        have te : eval .ne t=some (!decide (j-1=0)) := by change t.zf.map (!·)=_; rw [tz]; rfl
        refine ⟨se.trans te.symm,?_,?_⟩
        · intro he
          have hz : j-1=0 := by
            by_contra hz
            simp only [se,hz,decide_false,Bool.not_false] at he
            cases he
          exact hz ▸ hp
        · intro he
          have hz : j-1≠0 := by
            intro hz
            simp only [se,hz,decide_true,Bool.not_true] at he
            cases he
          exact ⟨j-1,by omega_using [hj],by omega_using [hz],by omega_using [hb],hp⟩
      · exact RelCT.of_false (fun _ _ h => hb h.2.1)
    · exact RelCT.of_false (fun _ _ h => hj h.1)
  exact (RelCT.loop I hs (Joint.top c)).mono (fun _ _ h => ⟨by omega_using [hn, ht],by omega_using [],h⟩) (fun _ _ h => h)

/-- The loop, after the top digit's copy if `peel`. -/
theorem jointRun_relCT {c : Joint.Cfg} {double : Prog isa} (hn : 0<c.K.M.n)
    {Pre : State → State → Prop} (R : Nat → State → State → Prop)
    (seed : c.peel=true → RelCT isa Pre (Joint.digits c).inline (R (Joint.top c)))
    (pre : c.peel=false → ∀ s t,Pre s t → R (Joint.top c) s t)
    (step : ∀ j,j<Joint.top c → RelCT isa (R (j+1)) (Joint.step c double).inline (fun s t =>
      R j s t ∧ s.zf=some (decide (j=0)) ∧ t.zf=some (decide (j=0)))) :
    RelCT isa Pre (Joint.run c double).inline (R 0) := by
  rw [Joint.run]
  split
  · rename_i hp
    exact RelCT.seq (seed hp) (jointLoop_relCT hn R step)
  · rename_i hp
    exact (jointLoop_relCT hn R step).mono (pre (by simpa using hp)) (fun _ _ h => h)

end VG.Proof.Weierstrass.X86_64

end

end

/-! The carry digit followed by `64 n` shared doubles computes the two-scalar sum. -/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64
open VG VG.X86_64 VG.Impl.Mont VG.Impl.Weierstrass VG.Impl.Weierstrass.X86_64
open VG.Proof.Mont VG.Proof.Mont.X86_64 Spec.Weierstrass
open VG.Proof.X25519.X86_64 (Keeps)

structure JointLoopKeep (M : Mod) (base : Addr) (W : List Nat) (s t : State) : Prop where
  regs : KeepRegs (.rbx::clob M.n) s t
  unch : Unch base (W.map (·,8*M.n)++[(M.tmp,8*M.n)]) s.mem t.mem

theorem JointLoopKeep.refl (M : Mod) (base : Addr) (W : List Nat) (s : State) :
    JointLoopKeep M base W s s := ⟨⟨fun _ _ => rfl,rfl,rfl⟩,fun _ _ => rfl⟩

theorem JointLoopKeep.trans {M : Mod} {base : Addr} {W : List Nat} {s t u : State}
    (h : JointLoopKeep M base W s t) (h' : JointLoopKeep M base W t u) :
    JointLoopKeep M base W s u := ⟨h.regs.trans h'.regs,fun x hx => (h'.unch x hx).trans (h.unch x hx)⟩

theorem JointLoopKeep.of_prog {M : Mod} {base : Addr} {W : List Nat} {s t : State}
    (h : ProgKeep M base W s t) : JointLoopKeep M base W s t :=
  ⟨(⟨h.gpr,h.rd,h.wr⟩ : KeepRegs (clob M.n) s t).mono (fun _ hr => List.mem_cons_of_mem _ hr),h.unch⟩

theorem JointLoopKeep.of_keeps {M : Mod} {base : Addr} {W : List Nat} {s t : State}
    (h : Keeps [.rbx] s t) : JointLoopKeep M base W s t :=
  ⟨(⟨h.1,h.2.2.1,h.2.2.2⟩ : KeepRegs [.rbx] s t).mono (by regions_sub),fun x _ => congrFun h.2.1 x⟩

section
variable {c : Joint.Cfg} {C : Curve} {base T : Addr} {size u v : Nat}
    {G Q : Point C} {row : JointGeneratorRow c.K.M.n C G (jointGTop c)}
    (hL : JointAddLayout c size) (hm : UnitMod C.p (2^(64*c.K.M.n)))
    (hC : Law C) (hd : JDblOk C c.dbl) (hOne : c.K.one<C.p)
    (hOneVal : toM C.p (2^(64*c.K.M.n)) c.K.one=1)
    (hG : onCurve C G=true) (hQ : onCurve C Q=true)

include hL hm hC hd hOne hOneVal hG hQ

theorem jointDigits_core_ok {j : Nat} {A : Point C} {s : State}
    (hA : onCurve C A=true)
    (hs : JointCore c C base size Q u v (JointGenerator c C base T size row) A s)
    (hj : j<64*c.K.M.n+1) (hb : s.gpr .rbx=BitVec.ofNat 64 j) :
    WP isa (Joint.digits c).inline s fun t => ProgKeep c.K.M base (jointWork c) s t ∧
      JointCore c C base size Q u v (JointGenerator c C base T size row)
        (add (add A (FastNaf.point C Q 5 v j)) (FastNaf.point C G c.gw u j)) t := by
  rw [Joint.digits]
  simp only [Code.inline]
  apply WP.seq
  refine WP.mono (jointCachedDigit_ok hL hm hC hd hOne hQ hA hs
    (JointGenerator.workKeep hL.lookup.layout hs.field.mod.tmp) hj hb) fun a ⟨ka,ca⟩ => ?_
  refine WP.mono (jointFixedDigit_ok hL hm hC hd hOne hOneVal hG
    (hC.onCurve_add hA (FastNaf.onCurve_point hC hQ 5 v j)) ca hj
    ((ka.gpr _ (rbx_not_clob _)).trans hb)) fun t ⟨kt,ct⟩ => ⟨ka.trans kt,ct⟩

variable {double : Prog isa}
    (hdouble : ∀ A s,onCurve C A=true →
      JointCore c C base size Q u v (JointGenerator c C base T size row) A s →
      WP isa double.inline s fun t => ProgKeep c.K.M base (jointWork c) s t ∧
        JointCore c C base size Q u v (JointGenerator c C base T size row) (add A A) t)

include hdouble

theorem jointStep_core_ok (hu : u<2^(Joint.sbits c)) (hv : v<2^(Joint.sbits c)) {j : Nat} {s : State}
    (hj : j<Joint.top c)
    (hs : JointCore c C base size Q u v (JointGenerator c C base T size row) (jointPoint G Q u v (j+1) c.gw) s)
    (hb : s.gpr .rbx=BitVec.ofNat 64 (j+1)) :
    WP isa (Joint.step c double).inline s fun t => JointLoopKeep c.K.M base (jointWork c) s t ∧
      JointCore c C base size Q u v (JointGenerator c C base T size row) (jointPoint G Q u v j c.gw) t ∧
      t.gpr .rbx=BitVec.ofNat 64 j ∧ t.zf=some (decide (j=0)) := by
  have := hL.lookup.layout.n
  have ht := joint_top_le c
  have hA := jointPoint_curve hC hG hQ u v (j+1) c.gw
  rw [Joint.step]
  simp only [Code.inline]
  apply WP.seq
  refine WP.mono_syms (decRbx_ok s (by omega_using []) (by omega_using [hj, this, ht]) hb) fun a ⟨ab,ka⟩ sa => ?_
  have ab' : a.gpr .rbx=BitVec.ofNat 64 j := by rw [ab, Nat.add_sub_cancel]
  have ca := hs.of_keeps ka (by decide) (fun n hn hn' ho => (hs.external n hn hn' ho).of_keeps ka sa)
  -- The doubling, but where `R` is `O` (`j = Joint.sbits c`, the first iteration).
  have hg : WP isa (Joint.guardDouble c double).inline a fun b =>
      ProgKeep c.K.M base (jointWork c) a b ∧
      JointCore c C base size Q u v (JointGenerator c C base T size row)
        (add (jointPoint G Q u v (j+1) c.gw) (jointPoint G Q u v (j+1) c.gw)) b ∧
      b.gpr .rbx=BitVec.ofNat 64 j := by
    rw [Joint.guardDouble]
    split
    · exact WP.mono (hdouble _ a hA ca) fun b ⟨kb,cb⟩ =>
        ⟨kb,cb,(kb.gpr _ (rbx_not_clob _)).trans ab'⟩
    simp only [Code.inline]
    refine WP.seq (WP.mono_syms (cmpRbxImm_ok a (k:=Joint.sbits c) (by omega_using [hj, this, ht]) (by omega_using [this, ht]) ab')
      fun a' ⟨az,ka'⟩ sa' => ?_)
    have ca' := ca.of_keeps ka' (by decide) (fun n hn hn' ho => (ca.external n hn hn' ho).of_keeps ka' sa')
    have kp' : ProgKeep c.K.M base (jointWork c) a a' := jointKeeps_prog ka' (by simp)
    have ab'' : a'.gpr .rbx=BitVec.ofNat 64 j := (ka'.1 .rbx (by simp)).trans ab'
    refine WP.ite (decide (j=Joint.sbits c)) az (fun h => ?_) (fun _ => ?_)
    · apply WP.block_nil
      have hj' : j=Joint.sbits c := of_decide_eq_true h
      have e : add (jointPoint G Q u v (j+1) c.gw) (jointPoint G Q u v (j+1) c.gw)=jointPoint G Q u v (j+1) c.gw := by
        rw [hj', jointPoint_topB G Q hu hv c.gw]; rfl
      exact ⟨kp', by rw [e]; exact ca', ab''⟩
    · exact WP.mono (hdouble _ a' hA ca') fun b ⟨kb,cb⟩ =>
        ⟨kp'.trans kb, cb, (kb.gpr _ (rbx_not_clob _)).trans ab''⟩
  apply WP.seq
  refine WP.mono hg fun b ⟨kb,cb,bb⟩ => ?_
  apply WP.seq
  refine WP.mono (jointDigits_core_ok hL hm hC hd hOne hOneVal hG hQ
    (hC.onCurve_add hA hA) cb (by omega_using [hj, ht]) bb) fun d ⟨kd,cd⟩ => ?_
  rw [jointPoint_step hC hG hQ (gw:=c.gw)] at cd
  have db : d.gpr .rbx=BitVec.ofNat 64 j := (kd.gpr _ (rbx_not_clob _)).trans bb
  refine WP.mono_syms (testRbx_ok d (by omega_using [hj, this, ht]) db) fun t ⟨tz,kt⟩ st => ?_
  have ct := cd.of_keeps kt (by decide) (fun n hn hn' ho => (cd.external n hn hn' ho).of_keeps kt st)
  have kp : ProgKeep c.K.M base (jointWork c) d t := jointKeeps_prog kt (by simp)
  exact ⟨(JointLoopKeep.of_keeps ka).trans (JointLoopKeep.of_prog (kb.trans (kd.trans kp))),
    ct,(kt.1 .rbx (by simp)).trans db,tz⟩

theorem jointLoop_core_ok (hu : u<2^(Joint.sbits c)) (hv : v<2^(Joint.sbits c)) {s : State}
    (hs : JointCore c C base size Q u v (JointGenerator c C base T size row)
      (jointPoint G Q u v (Joint.top c) c.gw) s)
    (hb : s.gpr .rbx=BitVec.ofNat 64 (Joint.top c)) :
    WP isa (Code.loop (Joint.step c double) .ne).inline s fun t => JointLoopKeep c.K.M base (jointWork c) s t ∧
      JointCore c C base size Q u v (JointGenerator c C base T size row) (add (mul u G) (mul v Q)) t ∧
      t.gpr .rbx=0 := by
  let I := fun j t => JointLoopKeep c.K.M base (jointWork c) s t ∧
    JointCore c C base size Q u v (JointGenerator c C base T size row) (jointPoint G Q u v j c.gw) t ∧
    t.gpr .rbx=BitVec.ofNat 64 j
  have := hL.lookup.layout.n
  have := joint_top_le c
  have := joint_top_pos (c:=c) (by omega_arith)
  apply countLoop_ok (Inv:=I) (n:=Joint.top c)
  · intro j a hj1 hj256 hi
    obtain ⟨ka,ca,ab⟩ := hi
    have he : j-1+1=j := by omega_using [hj1]
    refine WP.mono (jointStep_core_ok hL hm hC hd hOne hOneVal hG hQ hdouble hu hv
      (by omega_using [hj1, hj256]) (he.symm ▸ ca) (he.symm ▸ ab)) fun t ⟨kt,ct,tb,tz⟩ => ⟨⟨ka.trans kt,ct,tb⟩,tz⟩
  · intro t ht
    obtain ⟨kt,ct,tb⟩ := ht
    rw [jointPoint_zero (gw:=c.gw)] at ct
    exact ⟨kt,ct,tb⟩
  · omega_arith
  · exact ⟨JointLoopKeep.refl _ _ _ _,hs,hb⟩

theorem jointRun_core_ok {s : State} (hu : u<2^(Joint.sbits c)) (hv : v<2^(Joint.sbits c))
    (hs : JointCore c C base size Q u v (JointGenerator c C base T size row) .infinity s)
    (hb : s.gpr .rbx=BitVec.ofNat 64 (Joint.top c)) :
    WP isa (Joint.run c double).inline s fun t => JointLoopKeep c.K.M base (jointWork c) s t ∧
      JointCore c C base size Q u v (JointGenerator c C base T size row) (add (mul u G) (mul v Q)) t ∧
      t.gpr .rbx=0 := by
  rw [Joint.run]
  split
  · rename_i hp
    rw [joint_top_peel hp] at hb
    simp only [Code.inline]
    apply WP.seq
    refine WP.mono (jointDigits_core_ok hL hm hC hd hOne hOneVal hG hQ (A:=.infinity)
      rfl hs (by omega_using []) hb) fun a ⟨ka,ca⟩ => ?_
    have he := jointPoint_step hC hG hQ u v (64*c.K.M.n) c.gw
    rw [jointPoint_topB G Q (joint_sbits_lt hu) (joint_sbits_lt hv) c.gw] at he
    change add (add .infinity (FastNaf.point C Q 5 v (64*c.K.M.n)))
      (FastNaf.point C G c.gw u (64*c.K.M.n))=jointPoint G Q u v (64*c.K.M.n) c.gw at he
    rw [he,← joint_top_peel hp] at ca
    refine WP.mono (jointLoop_core_ok hL hm hC hd hOne hOneVal hG hQ hdouble hu hv ca
      ((ka.gpr _ (rbx_not_clob _)).trans (hb.trans (by rw [joint_top_peel hp])))) fun t ⟨kt,ct,tb⟩ =>
      ⟨(JointLoopKeep.of_prog ka).trans kt,ct,tb⟩
  · rename_i hp
    have hp' : c.peel=false := by simpa using hp
    rw [← jointPoint_topB G Q hu hv c.gw,← joint_top_guard hp'] at hs
    exact jointLoop_core_ok hL hm hC hd hOne hOneVal hG hQ hdouble hu hv hs hb
end
end VG.Proof.Weierstrass.X86_64
