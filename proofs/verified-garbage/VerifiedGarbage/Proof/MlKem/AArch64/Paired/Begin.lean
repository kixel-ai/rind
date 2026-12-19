module

public import VerifiedGarbage.Proof.MlKem.AArch64.Paired.Start
import VerifiedGarbage.Proof.MlKem.AArch64.Paired.NextBlock
public import VerifiedGarbage.Proof.MlKem.AArch64.Paired.Resume
import VerifiedGarbage.Proof.MlKem.AArch64.Rej8Constants
import VerifiedGarbage.Proof.MlKem.AArch64.Noise.Cover
import VerifiedGarbage.Proof.MlKem.AArch64.Paired.Output
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.MlKem.AArch64.Shared
import VerifiedGarbage.Proof.Framework.WriteBytes
import VerifiedGarbage.Proof.MlKem.AArch64.CodecV.Dd10Step
import VerifiedGarbage.Proof.MlKem.AArch64.CodecV.Blocks
import VerifiedGarbage.Proof.MlKem.AArch64.NttVec
import VerifiedGarbage.Proof.MlKem.Compress
import VerifiedGarbage.Proof.MlKem.Encode
import VerifiedGarbage.Proof.Rc4.AArch64.Vec
import VerifiedGarbage.Proof.Sha3.AArch64.Neon.X2
import VerifiedGarbage.Proof.Sha3.AArch64.Neon.Pair
import VerifiedGarbage.Proof.Sha3.AArch64.Sha3.Boundary
import VerifiedGarbage.Proof.Framework.Block
public import VerifiedGarbage.Proof.MlKem.AArch64.Lay
public import VerifiedGarbage.Proof.Sha3.AArch64.Neon.X2Lit
public import VerifiedGarbage.Impl.MlKem.AArch64.Paired
public import VerifiedGarbage.Proof.MlKem.AArch64.Paired.Checkpoint
public import VerifiedGarbage.Proof.MlKem.AArch64.Rej8Vector
public import VerifiedGarbage.Proof.MlKem.AArch64.Rej8Segment
import VerifiedGarbage.Proof.MlKem.AArch64.Rej8Keep
import VerifiedGarbage.Proof.MlKem.AArch64.HashProof
import VerifiedGarbage.Proof.MlKem.AArch64.Paired.Memory
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.AddrArith

/-! ### `MlKem.AArch64.Paired.Initial`, which this module and modules that import it used -/

section

@[expose] public section
namespace VG.Proof.MlKem.AArch64.Paired
open VG VG.AArch64 VG.Proof.MlKem.AArch64 VG.Spec.MlKem VG.Proof.MlKem
open VG.Impl.MlKem.AArch64

/-- The loop over the two streams. -/
def initialCode (w16 : Bool := false) : Prog isa := Paired.rejectLoop w16

def initialRegions (p a b : Addr) : List Region :=
 [polyRegion a,polyRegion b,⟨p+BitVec.ofNat 64 1680,16⟩,⟨p+BitVec.ofNat 64 1696,16⟩]

/-- The registers `initialCode` changes. -/
def initialRegs : List Reg :=
 [.x0,.x1,.x2,.x3,.x4,.x5,.x6,.x7,.x8,.x9,.x10,.x11,.x12,.x13,.x14,.x15,.x20,.x21,.x22,.x23]

structure InitialPostW (w16 : Bool) (A B : Nat→Byte) (p a b : Addr) (s t : State) : Prop where
  keep : Keep initialRegs s t
  frame : Frame (initialRegions p a b) s.mem t.mem
  first : Rej8.Scalar.CoeffsW w16 t.mem a (sampleAfter [] A 168)
  second : Rej8.Scalar.CoeffsW w16 t.mem b (sampleAfter [] B 168)
  savedA : checkpointW w16 (p+BitVec.ofNat 64 1680) a (sampleAfter [] A 168) t.mem
  savedB : checkpointW w16 (p+BitVec.ofNat 64 1696) b (sampleAfter [] B 168) t.mem
  both : (t.gpr .x6).toNat=if (sampleAfter [] A 168).length=256 ∧ (sampleAfter [] B 168).length=256 then 1 else 0
  constants : Rej8.Constants t

/-! ## One stream -/

/-- The entry of a stream's rejection: its buffer at `x20`, its output at `x21`. -/
def oneEntry : List Instr :=
  [mov .x2 .x20,mov .x3 .x21,.movz .x .x4 256 0,.movz .x .x5 168 0,.movz .x .x9 3329 0,.movz .x .x10 15 0]

/-- The end of an iteration: the flag, the next stream's pointers, and `x6 = 0` after the last. -/
def oneNext : List Instr :=
  [.logic .and .x .x22 .x22 .x0,.addImm .x .x20 .x20 504,mov .x21 .x23,.addImm .x .x1 .x1 16,
    .sub .x .x6 .x1 .x19,.subImm .x .x6 .x6 1712]

/-- The stream's cursor to its slot at `x1`. -/
def oneStore : List Instr := [.str .x .x3 .x1 0,.str .x .x4 .x1 8]

/-- An iteration of `rejectBoth`. -/
def oneBody (w16 : Bool := false) : Prog isa :=
  seqs [.block oneEntry,Rej8.rejLoop w16,.block (oneStore ++ oneNext)]

/-- A stream ready for its first three blocks' rejection: its blocks at `x20`,
its output at `x21`, its cursor slot at `x1`. -/
structure OneReadyR (w16 : Bool) (B : Nat→Byte) (s : State) : Prop where
  env : Rej8.EnvW w16 168 B (s.gpr .x20) (s.gpr .x21) s
  constants : Rej8.Constants s
  out0 : InRegions s.wr (s.gpr .x1) 8
  out1 : InRegions s.wr (s.gpr .x1+8) 8
  apart : (polyRegion (s.gpr .x21)).Disjoint ⟨s.gpr .x1,16⟩

def oneRegs : List Reg :=
 [.x0,.x1,.x2,.x3,.x4,.x5,.x6,.x7,.x8,.x9,.x10,.x11,.x12,.x13,.x14,.x15,.x20,.x21,.x22]

/-- 1 when `L` is complete. -/
def doneFlag (L : List Zq) : BitVec 64 := if L.length=256 then 1 else 0

structure OnePostW (w16 : Bool) (B : Nat→Byte) (t u : State) : Prop where
  keep : Keep oneRegs t u
  frame : Frame [polyRegion (t.gpr .x21),⟨t.gpr .x1,16⟩] t.mem u.mem
  coeffs : Rej8.Scalar.CoeffsW w16 u.mem (t.gpr .x21) (sampleAfter [] B 168)
  saved : checkpointW w16 (t.gpr .x1) (t.gpr .x21) (sampleAfter [] B 168) u.mem
  flag : u.gpr .x22=t.gpr .x22 &&& doneFlag (sampleAfter [] B 168)
  x20 : u.gpr .x20=t.gpr .x20+BitVec.ofNat 64 504
  x21 : u.gpr .x21=t.gpr .x23
  x1 : u.gpr .x1=t.gpr .x1+BitVec.ofNat 64 16
  x6 : u.gpr .x6=t.gpr .x1+BitVec.ofNat 64 16-t.gpr .x19-BitVec.ofNat 64 1712
  constants : Rej8.Constants u

theorem oneEntry_ok {w16 : Bool} {t : State} {B : Nat→Byte} (h : OneReadyR w16 B t) :
    WP isa (.block oneEntry) t fun u => Only [.x2,.x3,.x4,.x5,.x9,.x10] t u ∧
      Rej8.EntryW w16 [] 168 B (t.gpr .x20) (t.gpr .x21) u := by
  have hw : WP isa (.block oneEntry) t fun u =>
      Only [.x2,.x3,.x4,.x5,.x9,.x10] t u ∧ u.gpr .x2=t.gpr .x20 ∧ u.gpr .x3=t.gpr .x21 ∧
      (u.gpr .x4).toNat=256 ∧ (u.gpr .x5).toNat=168 ∧ (u.gpr .x9).toNat=q ∧ (u.gpr .x10).toNat=15 := by
    refine wp_mov fun a ha ea => wp_mov fun b hb eb =>
      wp_movz fun c hc ec => wp_movz fun d hd ed => wp_movz fun e he ee =>
      wp_movz fun u hu eu => wp_nil ?_
    refine ⟨(((((ha.trans hb).trans hc).trans hd).trans he).trans hu).mono,?_,?_,?_,?_,?_,?_⟩
    · rw [hu.get .x2,he.get .x2,hd.get .x2,hc.get .x2,hb.get .x2,ea]
    · rw [hu.get .x3,he.get .x3,hd.get .x3,hc.get .x3,eb,ha.get .x21]
    · rw [hu.get .x4,he.get .x4,hd.get .x4,ec]; rfl
    · rw [hu.get .x5,he.get .x5,ed]; rfl
    · rw [hu.get .x9,ee]; rfl
    · rw [eu]; rfl
  refine WP.mono (WP.keepV (by rfl) hw) fun u ⟨⟨hk,x2,x3,x4,x5,x9,x10⟩,hv⟩ => ⟨hk,?_⟩
  refine ⟨h.env.transfer hk.mem hk.rd hk.wr (hk.get .x16),?_,by simp,
    fun _ h => False.elim (Nat.not_lt_zero _ h),x2,?_,x4,x5,x9,x10⟩
  · exact ⟨by rw [hv]; exact h.constants.index,by rw [hv]; exact h.constants.mask,
      by simpa only [hv] using h.constants.q,by simpa only [hv] using h.constants.weights,
      by simpa only [hv] using h.constants.zero⟩
  · simpa only [List.length_nil,cAddr,Nat.mul_zero,ptr_zero] using x3

theorem oneBody_ok {w16 : Bool} {t : State} {B : Nat→Byte} (h : OneReadyR w16 B t) :
    WP isa (oneBody w16) t (OnePostW w16 B t) := by
  have z0 : ∀ x : Addr, x+BitVec.ofNat 64 0=x := ptr_zero
  change WP isa (.seq (.block oneEntry) (.seq (Rej8.rejLoop w16) (.block (oneStore ++ oneNext)))) t _
  refine WP.seq (WP.mono (oneEntry_ok h) fun a ⟨ha,he⟩ => ?_)
  refine WP.seq (WP.mono (Rej8.WP.constants (Rej8.segment_ok he (by decide) (by decide)) he.constants
    (by cases w16 <;> rfl)) fun b ⟨hb,cb⟩ => ?_)
  have b1 : b.gpr .x1=t.gpr .x1 := (hb.keep.get .x1).trans (ha.get .x1)
  have bw : b.wr=t.wr := hb.acc.wr.trans (ha.wr)
  have h0 : InRegions b.wr (b.gpr .x1+BitVec.ofNat 64 0) 8 := by rw [z0,b1,bw]; exact h.out0
  have h1 : InRegions b.wr (b.gpr .x1+BitVec.ofNat 64 (0+8)) 8 := by rw [b1,bw]; exact h.out1
  have hd : (polyRegion (t.gpr .x21)).Disjoint ⟨b.gpr .x1+BitVec.ofNat 64 0,16⟩ := by rw [z0,b1]; exact h.apart
  refine WP.block_append (WP.mono (Rej8.WP.constants (store_ok b (r:=.x1) (slot:=0) (by decide) (by decide)
    hb.acc.len hb.acc.coeffs hb.acc.x3 hb.acc.x4 h0 h1 hd) cb (by rfl)) fun c ⟨hc,cc⟩ => ?_)
  rw [z0,b1] at hc
  have blk : WP isa (.block oneNext) c fun u => Only ([.x22]++[.x20]++[.x21]++[.x1]++[.x6]++[.x6]) c u ∧
      u.gpr .x22=c.gpr .x22 &&& c.gpr .x0 ∧ u.gpr .x20=c.gpr .x20+BitVec.ofNat 64 504 ∧
      u.gpr .x21=c.gpr .x23 ∧ u.gpr .x1=c.gpr .x1+BitVec.ofNat 64 16 ∧
      u.gpr .x6=c.gpr .x1+BitVec.ofNat 64 16-c.gpr .x19-BitVec.ofNat 64 1712 :=
    wp_and fun u₁ k₁ e₁ => wp_addImm (by decide) fun u₂ k₂ e₂ => wp_mov fun u₃ k₃ e₃ =>
      wp_addImm (by decide) fun u₄ k₄ e₄ => wp_sub fun u₅ k₅ e₅ => wp_subImm (by decide) fun u k₆ e₆ =>
      wp_nil ⟨((((k₁.trans k₂).trans k₃).trans k₄).trans k₅).trans k₆,
        by rw [k₆.get .x22,k₅.get .x22,k₄.get .x22,k₃.get .x22,k₂.get .x22,e₁],
        by rw [k₆.get .x20,k₅.get .x20,k₄.get .x20,k₃.get .x20,e₂,k₁.get .x20],
        by rw [k₆.get .x21,k₅.get .x21,k₄.get .x21,e₃,k₂.get .x23,k₁.get .x23],
        by rw [k₆.get .x1,k₅.get .x1,e₄,k₃.get .x1,k₂.get .x1,k₁.get .x1],
        by rw [e₆,e₅,e₄,k₄.get .x19,k₃.get .x1,k₃.get .x19,k₂.get .x1,k₂.get .x19,k₁.get .x1,k₁.get .x19]⟩
  refine WP.mono (Rej8.WP.constants blk cc (by rfl)) fun u ⟨⟨ku,e22,e20,e21,e1,e6⟩,cu⟩ => ?_
  have kc : Keep ([.x2,.x3,.x4,.x5,.x9,.x10]++(.x0::Rej8.Scalar.lRegs)++[]) t c :=
    (ha.keep.trans hb.keep).trans hc.keep
  have c0 : c.gpr .x0=doneFlag (sampleAfter [] B 168) := by
    apply BitVec.eq_of_toNat_eq
    rw [hc.keep.get .x0,hb.status,doneFlag]
    split <;> rfl
  have ct : ∀ r, r ∉ [.x2,.x3,.x4,.x5,.x9,.x10]++(.x0::Rej8.Scalar.lRegs)++[] → c.gpr r=t.gpr r :=
    fun r hr => kc.gpr r hr
  have fb : Frame [polyRegion (t.gpr .x21)] t.mem b.mem := by rw [←ha.mem]; exact hb.acc.frame
  refine ⟨(kc.trans ku.keep).mono,?_,?_,?_,?_,?_,?_,?_,?_,cu⟩
  · rw [ku.mem]
    exact (fb.mono (by simp)).trans (hc.frame.mono (by simp))
  · rw [ku.mem]; exact hc.coeffs
  · rw [ku.mem]; exact hc.checkpoint
  · rw [e22,c0,ct .x22 (by decide)]
  · rw [e20,ct .x20 (by decide)]
  · rw [e21,ct .x23 (by decide)]
  · rw [e1,ct .x1 (by decide)]
  · rw [e6,ct .x1 (by decide),ct .x19 (by decide)]

theorem one_and_doneFlag (L : List Zq) : (1 : BitVec 64) &&& doneFlag L=doneFlag L := by
  unfold doneFlag; split <;> rfl

theorem x6_after (p : Addr) (c : Nat) :
    p+BitVec.ofNat 64 c+BitVec.ofNat 64 16-p-BitVec.ofNat 64 1712=BitVec.ofNat 64 (c+16)-BitVec.ofNat 64 1712 := by
  rw [BitVec.add_assoc,VG.Offset.add_sub_cancel_left,←BitVec.ofNat_add]

/-! ## Both streams -/

/-- The state before iteration `k` of `rejectLoop`, from `s`. -/
def InitialInv (w16 : Bool) (A B : Nat→Byte) (p oA oB : Addr) (s : State) : Nat → State → Prop
  | 0, t => Keep initialRegs s t ∧ Frame (initialRegions p oA oB) s.mem t.mem ∧ Rej8.Constants t ∧
      t.gpr .x20=p+BitVec.ofNat 64 400 ∧ t.gpr .x21=oA ∧ t.gpr .x23=oB ∧
      t.gpr .x1=p+BitVec.ofNat 64 1680 ∧ t.gpr .x22=1 ∧
      Rej8.EnvW w16 168 A (p+BitVec.ofNat 64 400) oA t ∧ Rej8.EnvW w16 168 B (p+BitVec.ofNat 64 904) oB t
  | 1, t => Keep initialRegs s t ∧ Frame (initialRegions p oA oB) s.mem t.mem ∧ Rej8.Constants t ∧
      t.gpr .x20=p+BitVec.ofNat 64 904 ∧ t.gpr .x21=oB ∧
      t.gpr .x1=p+BitVec.ofNat 64 1696 ∧ t.gpr .x22=doneFlag (sampleAfter [] A 168) ∧
      Rej8.Scalar.CoeffsW w16 t.mem oA (sampleAfter [] A 168) ∧
      checkpointW w16 (p+BitVec.ofNat 64 1680) oA (sampleAfter [] A 168) t.mem ∧
      Rej8.EnvW w16 168 B (p+BitVec.ofNat 64 904) oB t
  | _, t => Keep initialRegs s t ∧ Frame (initialRegions p oA oB) s.mem t.mem ∧ Rej8.Constants t ∧
      t.gpr .x22=doneFlag (sampleAfter [] A 168) &&& doneFlag (sampleAfter [] B 168) ∧
      Rej8.Scalar.CoeffsW w16 t.mem oA (sampleAfter [] A 168) ∧
      checkpointW w16 (p+BitVec.ofNat 64 1680) oA (sampleAfter [] A 168) t.mem ∧
      Rej8.Scalar.CoeffsW w16 t.mem oB (sampleAfter [] B 168) ∧
      checkpointW w16 (p+BitVec.ofNat 64 1696) oB (sampleAfter [] B 168) t.mem

/-- What `rejectBoth` needs, beyond the two streams' environments. -/
structure InitialPre (p oA oB : Addr) (s : State) : Prop where
  ptr : s.gpr .x19=p
  scratch : Covers [⟨p,2048⟩] s.wr
  da : (polyRegion oA).Disjoint ⟨p,2048⟩
  db : (polyRegion oB).Disjoint ⟨p,2048⟩
  dab : (polyRegion oA).Disjoint (polyRegion oB)
  dt : ∀mask<256,(Region.mk (s.gpr .x16+BitVec.ofNat 64 (16*mask)) 16).Disjoint ⟨p,2048⟩

theorem initialStep0_ok {w16 : Bool} {s t : State} {p oA oB : Addr} {A B : Nat→Byte}
    (h : InitialPre p oA oB s) (ht : InitialInv w16 A B p oA oB s 0 t) :
    WP isa (oneBody w16) t fun u => InitialInv w16 A B p oA oB s 1 u ∧ ((u.gpr .x6).toNat≠0 ↔ 0+1≠2) := by
  obtain ⟨kt,ft,ct,t20,t21,t23,t1,t22,ea,eb⟩ := ht
  have sA : Region.Sub ⟨p+BitVec.ofNat 64 1680,16⟩ ⟨p,2048⟩ := Offset.sub_base p (by decide)
  have tw : t.wr=s.wr := kt.wr
  have t19 : t.gpr .x19=p := (kt.get .x19).trans h.ptr
  have t16 : t.gpr .x16=s.gpr .x16 := kt.get .x16
  have ready : OneReadyR w16 A t :=
    ⟨by rw [t20,t21]; exact ea,ct,by rw [t1,tw]; exact Noise.inScratch h.scratch (by decide) (by decide),
      by rw [t1,tw,BitVec.add_assoc]; exact Noise.inScratch (off:=1688) h.scratch (by decide) (by decide),
      by rw [t1,t21]; exact h.da.sub_right sA⟩
  refine WP.mono (oneBody_ok ready) fun u hu => ?_
  have hf : Frame [polyRegion oA,⟨p+BitVec.ofNat 64 1680,16⟩] t.mem u.mem := by
    have := hu.frame; rw [t1,t21] at this; exact this
  have fu : Frame (initialRegions p oA oB) s.mem u.mem := ft.trans (hf.mono (by simp [initialRegions]))
  have eb' : Rej8.EnvW w16 168 B (p+BitVec.ofNat 64 904) oB u := by
    refine eb.frame hu.keep.rd hu.keep.wr (hu.keep.get .x16) hf ?_ ?_
    · simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
      exact ⟨(h.da.sub_right (Offset.sub_base _ (by decide))).symm,
        Offset.disjoint p (d:=904) (n:=508) (e:=1680) (k:=16) (by decide) (by decide) (by decide)⟩
    · intro mask hm
      simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
      exact ⟨ea.tableDisj mask hm,by rw [t16]; exact (h.dt mask hm).sub_right sA⟩
  have u6 : u.gpr .x6=BitVec.ofNat 64 (1680+16)-BitVec.ofNat 64 1712 := by
    rw [hu.x6,t1,t19,x6_after]
  refine ⟨⟨(kt.trans hu.keep).mono,fu,hu.constants,by rw [hu.x20,t20,ptr_add],by rw [hu.x21,t23],
    by rw [hu.x1,t1,ptr_add],by rw [hu.flag,t22,one_and_doneFlag],by rw [←t21]; exact hu.coeffs,by rw [←t21,←t1]; exact hu.saved,eb'⟩,?_⟩
  rw [u6]; decide

theorem initialStep1_ok {w16 : Bool} {s t : State} {p oA oB : Addr} {A B : Nat→Byte}
    (h : InitialPre p oA oB s) (ht : InitialInv w16 A B p oA oB s 1 t) :
    WP isa (oneBody w16) t fun u => InitialInv w16 A B p oA oB s 2 u ∧ ((u.gpr .x6).toNat≠0 ↔ 1+1≠2) := by
  obtain ⟨kt,ft,ct,t20,t21,t1,t22,ca,sa,eb⟩ := ht
  have sA : Region.Sub ⟨p+BitVec.ofNat 64 1680,16⟩ ⟨p,2048⟩ := Offset.sub_base p (by decide)
  have sB : Region.Sub ⟨p+BitVec.ofNat 64 1696,16⟩ ⟨p,2048⟩ := Offset.sub_base p (by decide)
  have tw : t.wr=s.wr := kt.wr
  have t19 : t.gpr .x19=p := (kt.get .x19).trans h.ptr
  have ready : OneReadyR w16 B t :=
    ⟨by rw [t20,t21]; exact eb,ct,by rw [t1,tw]; exact Noise.inScratch h.scratch (by decide) (by decide),
      by rw [t1,tw,BitVec.add_assoc]; exact Noise.inScratch (off:=1704) h.scratch (by decide) (by decide),
      by rw [t1,t21]; exact h.db.sub_right sB⟩
  refine WP.mono (oneBody_ok ready) fun u hu => ?_
  have hf : Frame [polyRegion oB,⟨p+BitVec.ofNat 64 1696,16⟩] t.mem u.mem := by
    have := hu.frame; rw [t1,t21] at this; exact this
  have u6 : u.gpr .x6=BitVec.ofNat 64 (1696+16)-BitVec.ofNat 64 1712 := by
    rw [hu.x6,t1,t19,x6_after]
  refine ⟨⟨(kt.trans hu.keep).mono,ft.trans (hf.mono (by simp [initialRegions])),hu.constants,
    by rw [hu.flag,t22],?_,?_,by rw [←t21]; exact hu.coeffs,by rw [←t21,←t1]; exact hu.saved⟩,?_⟩
  · refine coeffs_frame ca (sampleAfter_length_le (by decide) A 168) hf ?_
    simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    exact ⟨h.dab,h.da.sub_right sB⟩
  · refine checkpoint_frame sa hf ?_
    simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    exact ⟨(h.db.sub_right sA).symm,Offset.disjoint p (by decide) (by decide) (by decide)⟩
  · rw [u6]; decide

/-- `rejectStart`: both outputs, the first stream's pointers and the flag. -/
theorem rejectStart_ok {s : State} {a b : Nat} (ha : a<65536) (hb : b<65536) :
    WP isa (.block (Paired.rejectStart a b)) s fun t =>
      Only [.x21,.x23,.x20,.x1,.x22] s t ∧ t.gpr .x20=s.gpr .x19+BitVec.ofNat 64 400 ∧
        t.gpr .x21=s.gpr .x28+BitVec.ofNat 64 a ∧ t.gpr .x23=s.gpr .x28+BitVec.ofNat 64 b ∧
        t.gpr .x1=s.gpr .x19+BitVec.ofNat 64 1680 ∧ t.gpr .x22=1 := by
  unfold Paired.rejectStart
  rw [List.append_assoc]
  refine wp_ptrTo (by decide) ha fun t₁ k₁ e₁ => wp_ptrTo (by decide) hb fun t₂ k₂ e₂ =>
    wp_addImm (by decide) fun t₃ k₃ e₃ => wp_addImm (by decide) fun t₄ k₄ e₄ =>
    wp_movz fun t k₅ e₅ => wp_nil ⟨((((k₁.trans k₂).trans k₃).trans k₄).trans k₅).mono,?_,?_,?_,?_,?_⟩
  · rw [k₅.get .x20,k₄.get .x20,e₃,k₂.get .x19,k₁.get .x19]
  · rw [k₅.get .x21,k₄.get .x21,k₃.get .x21,k₂.get .x21,e₁]
  · rw [k₅.get .x23,k₄.get .x23,k₃.get .x23,e₂,k₁.get .x28]
  · rw [k₅.get .x1,e₄,k₃.get .x19,k₂.get .x19,k₁.get .x19]
  · rw [e₅]; rfl

theorem initial_ok {w16 : Bool} {s : State} {p oA oB : Addr} {A B : Nat→Byte}
    (pre : InitialPre p oA oB s) (i0 : InitialInv w16 A B p oA oB s 0 s) :
    WP isa (initialCode w16) s (InitialPostW w16 A B p oA oB s) := by
  refine WP.seq (WP.mono (count_loop (n:=2) (cr:=.x6) (body:=oneBody w16) (by decide)
    (InitialInv w16 A B p oA oB s) (fun k hk v hv => ?_) i0) fun u hu => ?_)
  · rcases (show k=0 ∨ k=1 by omega_using [hk]) with rfl|rfl
    · exact initialStep0_ok pre hv
    · exact initialStep1_ok pre hv
  obtain ⟨ku,fu,cu,u22,ca,sa,cb,sb⟩ := hu
  have fin : WP isa (.block [mov .x6 .x22]) u fun v => Only [.x6] u v ∧ v.gpr .x6=u.gpr .x22 :=
    wp_mov fun v kv ev => wp_nil ⟨kv,ev⟩
  refine WP.mono (Rej8.WP.constants fin cu (by rfl)) fun v ⟨⟨kv,ev⟩,cv⟩ => ?_
  refine ⟨(ku.trans kv.keep).mono,by rw [kv.mem]; exact fu,by rw [kv.mem]; exact ca,
    by rw [kv.mem]; exact cb,by rw [kv.mem]; exact sa,by rw [kv.mem]; exact sb,?_,cv⟩
  rw [ev,u22]; unfold doneFlag; (repeat' split) <;> simp_all

end VG.Proof.MlKem.AArch64.Paired

end

end

/-! # Initialize and parse the first three paired matrix blocks -/
@[expose] public section
namespace VG.Proof.MlKem.AArch64.Paired
variable {sha3 : Bool}
open VG VG.AArch64 VG.Impl.MlKem.AArch64
open VG.Proof.Sha3.AArch64.Neon
open VG.Proof.Sha3 (iterF)

/-- A pair whose two streams of three blocks are ready to be parsed. -/
structure ParseReady (A B : Spec.Sha3.State) (oa ob : Nat) (p outA outB table : Addr) (u : State) : Prop where
  context : Context p outA outB table u
  ptr : u.gpr .x19=p
  outLeft : u.gpr .x28+BitVec.ofNat 64 oa=outA
  outRight : u.gpr .x28+BitVec.ofNat 64 ob=outB
  symbol : u.syms "VG_MLKEM_REJ_SHUFFLE"=table
  left : ∀i<504,u.mem ((p+400)+BitVec.ofNat 64 i)=shakeStream A i
  right : ∀i<504,u.mem ((p+904)+BitVec.ofNat 64 i)=shakeStream B i

/-- What setting up `rejectLoop` writes. -/
def parsePrep (p : Addr) : List Region := [⟨p+1408,8⟩,linkSlot p]

/-- The state `rejectLoop` runs from, in the function. -/
structure LoopReady (w16 : Bool) (A B : Spec.Sha3.State) (p outA outB table : Addr) (v : State) : Prop where
  pre : InitialPre p outA outB v
  inv : InitialInv w16 (shakeStream A) (shakeStream B) p outA outB v 0 v
  tablePtr : v.gpr .x16=table

theorem ParseReady.slot {A B : Spec.Sha3.State} {oa ob : Nat} {p outA outB table : Addr} {u : State}
    (h : ParseReady A B oa ob p outA outB table u) : InRegions u.wr (p+BitVec.ofNat 64 1664) 8 :=
  Noise.inScratch h.context.scratch (by decide) (by decide)

/-- The constants, from the function's entry. -/
theorem loopReady_ok {w16 : Bool} {A B : Spec.Sha3.State} {oa ob : Nat} {p outA outB table : Addr} {u t e : State}
    (h : ParseReady A B oa ob p outA outB table u)
    (kt : Only [.x21,.x23,.x20,.x1,.x22] u t) (t20 : t.gpr .x20=u.gpr .x19+BitVec.ofNat 64 400)
    (t21 : t.gpr .x21=u.gpr .x28+BitVec.ofNat 64 oa) (t23 : t.gpr .x23=u.gpr .x28+BitVec.ofNat 64 ob)
    (t1 : t.gpr .x1=u.gpr .x19+BitVec.ofNat 64 1680) (t22 : t.gpr .x22=1)
    (ke : Keep linkRegs t e) (me : e.mem=t.mem.writeW (p+BitVec.ofNat 64 1664) (t.gpr .x30))
    (se : e.syms=u.syms) :
    WP isa (.block Rej8.rejConsts) e fun v => Keep [.x9,.x16] e v ∧ Frame [⟨p+1408,8⟩] e.mem v.mem ∧
      Frame (parsePrep p) u.mem v.mem ∧ Context p outA outB table v ∧ LoopReady w16 A B p outA outB table v := by
  have e19 : e.gpr .x19=p := (ke.get .x19).trans ((kt.get .x19).trans h.ptr)
  refine WP.mono_syms (Rej8.constants_ok e (by
    rw [e19,ke.wr,kt.wr]; exact Noise.inScratch (off:=1408) h.context.scratch (by decide) (by decide)))
    fun v ⟨kv,cv,mv,tv⟩ syv => ?_
  have fe : Frame [linkSlot p] u.mem e.mem := by
    rw [me,kt.mem]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  have fv : Frame [⟨p+1408,8⟩] e.mem v.mem := by
    rw [mv,e19]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ 8)
  have fp : Frame (parsePrep p) u.mem v.mem := (fe.mono (by simp [parsePrep])).trans (fv.mono (by simp [parsePrep]))
  have fBig : Frame (stepWrites p outA outB) u.mem v.mem := fp.sub (by
    intro r hr; simp only [parsePrep,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · exact ⟨⟨p,2048⟩,by simp [stepWrites],Offset.sub_base p (by decide)⟩
    · exact ⟨⟨p,2048⟩,by simp [stepWrites],Offset.sub_base p (by decide)⟩)
  have kuv := (kt.keep.trans ke).trans kv
  have ctv := h.context.frame kuv.rd kuv.wr fBig
  have v19 : v.gpr .x19=p := (kv.get .x19).trans e19
  have v16 : v.gpr .x16=table := by rw [tv,syv,se,h.symbol]
  have dis : ∀ {o : Nat}, o=400 ∨ o=904 → ∀ r∈parsePrep p,(Region.mk (p+BitVec.ofNat 64 o) 504).Disjoint r := by
    intro o ho r hr; simp only [parsePrep,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl <;> rcases ho with rfl|rfl
    · exact Offset.disjoint p (e:=1408) (k:=8) (by decide) (by decide) (by decide)
    · exact Offset.disjoint p (e:=1408) (k:=8) (by decide) (by decide) (by decide)
    · exact Offset.disjoint p (by decide) (by decide) (by decide)
    · exact Offset.disjoint p (by decide) (by decide) (by decide)
  have streamA : ∀i<504,v.mem ((p+400)+BitVec.ofNat 64 i)=shakeStream A i := fun i hi =>
    (fp.bytes (dis (.inl rfl)) (by change 504≤2^64; decide) hi).trans (h.left i hi)
  have streamB : ∀i<504,v.mem ((p+904)+BitVec.ofNat 64 i)=shakeStream B i := fun i hi =>
    (fp.bytes (dis (.inr rfl)) (by change 504≤2^64; decide) hi).trans (h.right i hi)
  have ea := ctv.envW (w16 := w16) (N := 168) (off := 400) v16 (by decide) (by decide) (Or.inl rfl) streamA
  have eb := ctv.envW (w16 := w16) (N := 168) (off := 904) v16 (by decide) (by decide) (Or.inr rfl) streamB
  refine ⟨kv,fv,fp,ctv,⟨⟨v19,ctv.scratch,ctv.farA.symm,ctv.farB.symm,ctv.apart,?_⟩,
    ⟨Keep.refl _ _,Frame.refl _ _,cv,?_,?_,?_,?_,?_,ea,eb⟩,v16⟩⟩
  · intro mask hm; rw [v16]; exact ctv.tableScratch.sub_left (Rej8.table_sub table hm)
  · rw [kv.get .x20,ke.get .x20,t20,h.ptr]
  · rw [kv.get .x21,ke.get .x21,t21,h.outLeft]
  · rw [kv.get .x23,ke.get .x23,t23,h.outRight]
  · rw [kv.get .x1,ke.get .x1,t1,h.ptr]
  · rw [kv.get .x22,ke.get .x22,t22]

/-- The registers `rejectBoth` changes. -/
def parseRegs : List Reg := initialRegs++[.x16,.x17]

structure ParsePostW (w16 : Bool) (A B : Spec.Sha3.State) (p a b c : Addr) (s₀ s t : State) : Prop where
  keep : Keep parseRegs s t
  frame : Frame (stepWrites p a b) s.mem t.mem
  saved : Noise.Saved p s₀ t.mem
  progress : ProgressW w16 A B 3 p a b c t
  flag : (t.gpr .x6).toNat=if (accepted A 3).length=256 ∧ (accepted B 3).length=256 then 1 else 0

/-- `rejectLoop`, from its constants. -/
theorem loop_ok {w16 : Bool} {A B : Spec.Sha3.State} {p outA outB table : Addr} {s₀ v : State}
    (ctv : Context p outA outB table v) (hv : LoopReady w16 A B p outA outB table v)
    (pair : PairAt v.mem p (iterF 3 A) (iterF 3 B)) (saved : Noise.Saved p s₀ v.mem) :
    WP isa (initialCode w16) v fun t => Keep initialRegs v t ∧ ParsePostW w16 A B p outA outB table s₀ v t ∧
      t.mem.readW (p+BitVec.ofNat 64 1664) 64=v.mem.readW (p+BitVec.ofNat 64 1664) 64 := by
  refine WP.mono (initial_ok hv.pre hv.inv) fun t ht => ?_
  have ft := ht.frame
  have pt := pair_frame pair ft (by
    intro r hr; simp only [initialRegions,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ctv.farA.sub_left (Region.sub_prefix (by decide : 400≤2048))
    · exact ctv.farB.sub_left (Region.sub_prefix (by decide : 400≤2048))
    · exact Offset.base_disjoint p (by decide) (by decide)
    · exact Offset.base_disjoint p (by decide) (by decide))
  have dis : ∀ {o n : Nat}, o+n≤2048 → o+n≤1680 ∨ 1712≤o → ∀ r∈initialRegions p outA outB,
      (Region.mk (p+BitVec.ofNat 64 o) n).Disjoint r := by
    intro o n hn ho r hr
    simp only [initialRegions,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ctv.farA.sub_left (Offset.sub_base p hn)
    · exact ctv.farB.sub_left (Offset.sub_base p hn)
    · exact Offset.disjoint p (by omega_using [ho]) (by omega_using [hn]) (by decide)
    · exact Offset.disjoint p (by omega_using [ho]) (by omega_using [hn]) (by decide)
  have fBig : Frame (stepWrites p outA outB) v.mem t.mem := ft.sub (by
    intro r hr; simp only [initialRegions,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨_,by simp [stepWrites],fun _ h => h⟩
    · exact ⟨_,by simp [stepWrites],fun _ h => h⟩
    · exact ⟨⟨p,2048⟩,by simp [stepWrites],Offset.sub_base p (by decide)⟩
    · exact ⟨⟨p,2048⟩,by simp [stepWrites],Offset.sub_base p (by decide)⟩)
  exact ⟨ht.keep,⟨ht.keep.mono (by decide),fBig,saved.frame ft (dis (by decide) (by decide)),
    ⟨ctv.frame ht.keep.rd ht.keep.wr fBig,(ht.keep.get .x19).trans hv.pre.ptr,pt,ht.first,ht.second,
      ht.savedA,ht.savedB⟩,ht.both⟩,
    ft.readW (r := ⟨p+BitVec.ofNat 64 1664,8⟩) (Region.contains_self _ _) (dis (by decide) (by decide)) (by decide)⟩

/-- What the restored link register leaves. -/
theorem ParsePostW.link {w16 : Bool} {A B : Spec.Sha3.State} {p a b c : Addr} {s₀ s v w : State}
    (h : Frame (stepWrites p a b) s.mem v.mem ∧ Noise.Saved p s₀ v.mem ∧ ProgressW w16 A B 3 p a b c v ∧
      (v.gpr .x6).toNat=if (accepted A 3).length=256 ∧ (accepted B 3).length=256 then 1 else 0)
    (kw : Keep [.x30] v w) (mw : w.mem=v.mem) :
    Frame (stepWrites p a b) s.mem w.mem ∧ Noise.Saved p s₀ w.mem ∧ ProgressW w16 A B 3 p a b c w ∧
      (w.gpr .x6).toNat=if (accepted A 3).length=256 ∧ (accepted B 3).length=256 then 1 else 0 := by
  obtain ⟨f,sv,pr,fl⟩ := h
  refine ⟨by rw [mw]; exact f,by rw [mw]; exact sv,
    ⟨pr.context.frame kw.rd kw.wr (by rw [mw]; exact Frame.refl _ _),(kw.get .x19).trans pr.ptr,?_,?_,?_,?_,?_⟩,
    by rw [kw.get .x6]; exact fl⟩ <;> rw [mw]
  exacts [pr.pair,pr.left,pr.right,pr.saveLeft,pr.saveRight]

/-- **The first three blocks' rejection**, from the streams. -/
theorem parse_ok {w16 : Bool} {A B : Spec.Sha3.State} {oa ob : Nat} {p outA outB table : Addr} {s₀ u : State}
    (hoa : oa<65536) (hob : ob<65536) (h : ParseReady A B oa ob p outA outB table u)
    (pair : PairAt u.mem p (iterF 3 A) (iterF 3 B)) (saved : Noise.Saved p s₀ u.mem) :
    WP isa (Paired.rejectBoth oa ob w16) u (ParsePostW w16 A B p outA outB table s₀ u) := by
  refine WP.seq (WP.mono_syms (rejectStart_ok hoa hob) fun t ⟨kt,t20,t21,t23,t1,t22⟩ sy => ?_)
  refine WP.mono (linked_ok (rs := initialRegs++[.x16]) (P := fun v =>
      Frame (stepWrites p outA outB) u.mem v.mem ∧ Noise.Saved p s₀ v.mem ∧
      ProgressW w16 A B 3 p outA outB table v ∧
      (v.gpr .x6).toNat=if (accepted A 3).length=256 ∧ (accepted B 3).length=256 then 1 else 0)
    ((kt.get .x19).trans h.ptr) (by rw [kt.wr]; exact h.slot) (by decide) (by decide)
    (fun v w kw mw hp => ParsePostW.link hp kw mw)
    fun e ke me se => ?_) fun v ⟨kv,f,sv,pr,fl⟩ => ⟨(kt.keep.trans kv).mono (by decide),f,sv,pr,fl⟩
  refine WP.seq (WP.mono (loopReady_ok (w16 := w16) h kt t20 t21 t23 t1 t22 ke me (se.trans sy))
    fun v ⟨kv,fv,fp,ctv,hv⟩ => ?_)
  have fpBig : Frame (stepWrites p outA outB) u.mem v.mem := fp.sub (by
    intro r hr; simp only [parsePrep,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · exact ⟨⟨p,2048⟩,by simp [stepWrites],Offset.sub_base p (by decide)⟩
    · exact ⟨⟨p,2048⟩,by simp [stepWrites],Offset.sub_base p (by decide)⟩)
  have pv := pair_frame pair fp (by
    intro r hr; simp only [parsePrep,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · exact Offset.base_disjoint p (by decide) (by decide)
    · exact Offset.base_disjoint p (by decide) (by decide))
  have svv := saved.frame fp (by
    intro r hr; simp only [parsePrep,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · exact Offset.disjoint p (by decide) (by decide) (by decide)
    · exact Offset.disjoint p (by decide) (by decide) (by decide))
  have slot := fv.readW (r := ⟨p+BitVec.ofNat 64 1664,8⟩) (a := p+BitVec.ofNat 64 1664) (w := 64) (Region.contains_self _ _) (by
      intro r hr; rw [List.mem_singleton.mp hr]
      exact Offset.disjoint p (by decide) (by decide) (by decide)) (by decide)
  refine WP.mono (loop_ok ctv hv pv svv) fun t ⟨kt,ht,hs⟩ => ?_
  exact ⟨(kv.trans kt).mono (by decide),
    hs.trans slot,fpBig.trans ht.frame,ht.saved,ht.progress,ht.flag⟩

def beginCode (sha3 : Bool) (sb ss a b k oa ob : Nat) (w16 : Bool := false) : Prog isa :=
 .seq (.block (Impl.MlKem.AArch64.Paired.init sb ss a b k))
  (.seq (Impl.MlKem.AArch64.Paired.squeeze sha3)
   (Paired.rejectBoth oa ob w16))

def beginRegs : List Reg := startRegs++parseRegs

structure BeginPostW (w16 : Bool) (A B : Spec.Sha3.State) (p a b c : Addr) (s t : State) : Prop where
 keep : Keep beginRegs s t
 frame : Frame (stepWrites p a b) s.mem t.mem
 saved : Noise.Saved p s t.mem
 progress : ProgressW w16 A B 3 p a b c t
 flag : (t.gpr .x6).toNat=if (accepted A 3).length=256 ∧ (accepted B 3).length=256 then 1 else 0

theorem begin_ok {w16 : Bool} {s : State} {p seed outA outB table : Addr} {sb ss a b k oa ob : Nat}
    (hss : ss<65536) (hsb : sb+32≤32768) (h8 : sb%8=0)
    (hoa : oa<65536) (hob : ob<65536)
    (hp : s.gpr .x28+BitVec.ofNat 64 ss=p) (hseed : s.gpr .x28+BitVec.ofNat 64 sb=seed)
    (houtA : s.gpr .x28+BitVec.ofNat 64 oa=outA) (houtB : s.gpr .x28+BitVec.ofNat 64 ob=outB)
    (hin : ∀j<4,InRegions (s.rd++s.wr) (seed+BitVec.ofNat 64 (8*j)) 8)
    (hsep : (Region.mk seed 32).Disjoint ⟨p,2048⟩)
    (ctx : Context p outA outB table s) (ht : s.syms "VG_MLKEM_REJ_SHUFFLE"=table) :
    WP isa (beginCode sha3 sb ss a b k oa ob w16) s
      (BeginPostW w16 (seedState s.mem seed a k) (seedState s.mem seed b k) p outA outB table s) := by
  have combined := WP.mono_syms (start_ok (sha3 := sha3) (a := a) (b := b) (k := k) hss hsb h8 hp hseed hin ctx.scratch hsep)
    (R := fun u => WP isa (Paired.rejectBoth oa ob w16) u
      (BeginPostW w16 (seedState s.mem seed a k) (seedState s.mem seed b k) p outA outB table s))
    fun u ⟨ku,fu,svu,u19,_,pu,buA,buB⟩ sy => WP.mono (parse_ok hoa hob
      ⟨ctx.frame ku.rd ku.wr (fu.mono (by simp [stepWrites])),u19,by rw [ku.get .x28]; exact houtA,
        by rw [ku.get .x28]; exact houtB,by rw [sy]; exact ht,fun i hi => buA.byte hi,fun i hi => buB.byte hi⟩ pu svu)
      fun t h => ⟨(ku.trans h.keep).mono (by simp [beginRegs]),
        (fu.mono (by simp [stepWrites])).trans h.frame,h.saved,h.progress,h.flag⟩
  exact WP.seq (WP.mono (WP.seq_iff.mp combined) fun u hu => WP.seq hu)

end VG.Proof.MlKem.AArch64.Paired
