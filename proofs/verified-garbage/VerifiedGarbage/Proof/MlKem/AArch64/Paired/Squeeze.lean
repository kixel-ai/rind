module

public import VerifiedGarbage.Impl.MlKem.AArch64.Paired
public import VerifiedGarbage.Proof.MlKem.AArch64.Paired.SqueezeBlock

import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.AArch64.Call
import VerifiedGarbage.Proof.Framework.AArch64.Syms
public import VerifiedGarbage.Proof.MlKem.AArch64.Wp
/-! # Three native SHAKE128 blocks for each matrix stream -/

-- Formerly `VerifiedGarbage/Proof/MlKem/AArch64/Paired/SqueezeStep.lean`, which only this module imported.
section

/-! # One matrix-squeeze iteration and its public counter -/
@[expose] public section
namespace VG.Proof.MlKem.AArch64.Paired
variable {sha3 : Bool}
open VG VG.AArch64
open VG.Proof.Sha3.AArch64.Neon

def squeezeRegs : List Reg := blockRegs++[.x20,.x21,.x22]
/-- The squeeze's tail. -/
theorem tail_ok {s : State} {p a b : Addr} {A B : Spec.Sha3.State}
    (hp : s.gpr .x19 = p) (ha : s.gpr .x20 = a) (hb : s.gpr .x21 = b)
    (pair : PairAt s.mem p A B)
    (hin : ∀ i < 25, InRegions (s.rd ++ s.wr) (wordAddr p i) 16)
    (hwa : ∀ i < 21, InRegions s.wr (outAddr a i) 8)
    (hwb : ∀ i < 21, InRegions s.wr (outAddr b i) 8)
    (hd : (rateR21 a).Disjoint (rateR21 b))
    (hpa : (pairR p).Disjoint (rateR21 a)) (hpb : (pairR p).Disjoint (rateR21 b)) :
    WP isa (.block Impl.MlKem.AArch64.Paired.squeezeTail) s fun t =>
      Keep [.x6, .x7, .x20, .x21] s t ∧ Frame [rateR21 a, rateR21 b] s.mem t.mem ∧
      Rate21 t.mem a A ∧ Rate21 t.mem b B ∧ t.gpr .x20 = a + 168 ∧ t.gpr .x21 = b + 168 := by
  unfold Impl.MlKem.AArch64.Paired.squeezeTail
  rw [WP.block_append_iff]
  refine WP.mono (X2.squeeze_ok (n := 21) (by decide) hp ha hb
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) pair hd hpa hpb hin hwa hwb)
    fun u ⟨hu, hfu, hau, hbu⟩ => ?_
  refine wp_addImm (by decide) fun v1 h1 e1 => wp_addImm (by decide) fun t h2 e2 => wp_nil ?_
  obtain ku : Keep [.x6, .x7] s u := ⟨fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; exact hu.gpr r hr.1 hr.2,
    hu.rd, hu.wr, hu.sp, fun r _ => by rw [hu.vec]⟩
  obtain ot : Only [.x20, .x21] u t := (h1.trans h2).mono (by simp)
  have hm : t.mem = u.mem := ot.mem
  refine ⟨(ku.trans ot.keep).mono (by simp), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hm]; exact hfu
  · rw [hm]; exact hau
  · rw [hm]; exact hbu
  · rw [h2.get .x20 (by decide), e1, hu.gpr .x20 (by decide) (by decide), ha]; rfl
  · rw [e2, h1.get .x21 (by decide), hu.gpr .x21 (by decide) (by decide), hb]; rfl

/-- The word a linked call keeps `x30` in. -/
def linkSlot (p : Addr) : Region := ⟨p+BitVec.ofNat 64 1664,8⟩

theorem linkSlot_sub (p : Addr) : Region.Sub (linkSlot p) (X2.callR (p+1536)) := by
  have h := Offset.sub_base (p+BitVec.ofNat 64 1536) (d := 128) (n := 8) (k := 136) (by decide)
  rwa [BitVec.add_assoc,←BitVec.ofNat_add] at h

theorem linkSlot_contains (p : Addr) : (X2.callR (p+1536)).Contains (p+BitVec.ofNat 64 1664) 8 := by
  have h := Offset.contains_base (p+BitVec.ofNat 64 1536) (d := 128) (n := 8) (k := 136) (by decide) (by decide)
  rwa [BitVec.add_assoc,←BitVec.ofNat_add] at h

/-- A call that keeps `x30`, of code that keeps it and the word it is in: what
the code changes, and what it establishes of the memory and the other registers. -/
theorem linked_ok {name : String} {c : Prog isa} {s : State} {p : Addr} {rs : List Reg} {P : State → Prop}
    (h19 : s.gpr .x19=p) (hw : InRegions s.wr (p+BitVec.ofNat 64 1664) 8)
    (n19 : .x19∉rs) (n30 : .x30∉rs)
    (hP : ∀ u v, Keep [.x30] u v → v.mem=u.mem → P u → P v)
    (hc : ∀ t, Keep linkRegs s t → t.mem=s.mem.writeW (p+BitVec.ofNat 64 1664) (s.gpr .x30) → t.syms=s.syms →
      WP isa c t fun u => Keep rs t u ∧
        u.mem.readW (p+BitVec.ofNat 64 1664) 64=t.mem.readW (p+BitVec.ofNat 64 1664) 64 ∧ P u) :
    WP isa (Impl.MlKem.AArch64.Paired.linked name c) s fun v => Keep (rs++([.x16,.x17] : List Reg)) s v ∧ P v := by
  have save : WP isa (.block [.str .x .x30 .x19 1664]) s fun s₁ =>
      MemTo s s₁ (s.mem.writeW (p+BitVec.ofNat 64 1664) (s.gpr .x30)) :=
    wp_strx (a := p+BitVec.ofNat 64 1664) ⟨by decide,by decide⟩ (by rw [h19]) hw fun s₁ h₁ => wp_nil h₁
  refine WP.seq (WP.mono_syms save fun s₁ h₁ y₁ => ?_)
  have kl : Keep linkRegs s₁ s₁.callEntry :=
    ⟨fun r hr => State.callEntry_gpr s₁ hr,rfl,rfl,rfl,fun _ _ => rfl⟩
  have k₁ : Keep linkRegs s s₁.callEntry := (h₁.keep.trans kl).mono (by simp)
  obtain ⟨tr,u,he,ku,su,pu⟩ := hc _ k₁ h₁.mem y₁
  have hr : isa.ret s₁.callEntry u=some u := by
    simp only [isa,ret,ku.get .x30 n30,ite_true]
  have call : WP isa (.call name c) s₁ fun v => v=u := ⟨_,u,Exec.call (call_callEntry s₁) he hr,rfl⟩
  refine WP.seq (WP.mono call fun v hv => ?_)
  subst hv
  have kv := k₁.trans ku
  refine wp_ldrx (a := p+BitVec.ofNat 64 1664) ⟨by decide,by decide⟩
    (by rw [kv.gpr .x19 (by simp [linkRegs,n19]),h19])
    (by rw [kv.rd,kv.wr]; obtain ⟨R,hR,hh⟩ := hw; exact ⟨R,List.mem_append_right _ hR,hh⟩)
    fun w hw' ew => wp_nil ⟨⟨fun r hr' => ?_,hw'.rd.trans kv.rd,hw'.wr.trans kv.wr,hw'.sp.trans kv.sp,
      fun r hr' => (hw'.vcs r hr').trans (kv.vcs r hr')⟩,hP _ _ hw'.keep hw'.mem pu⟩
  by_cases h30 : r=.x30
  · subst h30
    rw [ew,su,State.callEntry_mem,h₁.mem,Mem.readW_writeW_self64]
  · simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,not_or] at hr'
    rw [hw'.gpr r (by simpa using h30),kv.gpr r (by simp [linkRegs,h30,hr'])]

/-- The call of the squeeze's tail. -/
theorem squeezeTailCall_ok {s : State} {p a b : Addr} {A B : Spec.Sha3.State}
    (hp : s.gpr .x19=p) (ha : s.gpr .x20=a) (hb : s.gpr .x21=b) (pair : PairAt s.mem p A B)
    (hin : ∀i<25,InRegions (s.rd++s.wr) (wordAddr p i) 16)
    (hwa : ∀i<21,InRegions s.wr (outAddr a i) 8)
    (hwb : ∀i<21,InRegions s.wr (outAddr b i) 8)
    (hd : (rateR21 a).Disjoint (rateR21 b))
    (hpa : (pairR p).Disjoint (rateR21 a)) (hpb : (pairR p).Disjoint (rateR21 b))
    (hpw : (pairR p).Disjoint (X2.callR (p+1536)))
    (hca : (X2.callR (p+1536)).Disjoint (rateR21 a)) (hcb : (X2.callR (p+1536)).Disjoint (rateR21 b))
    (hcov : Covers [X2.callR (p+1536)] s.wr) :
    WP isa Impl.MlKem.AArch64.Paired.squeezeTailCall s fun t =>
      Keep [.x6,.x7,.x20,.x21,.x16,.x17] s t ∧ Frame [rateR21 a,rateR21 b,X2.callR (p+1536)] s.mem t.mem ∧
      Rate21 t.mem a A ∧ Rate21 t.mem b B ∧ t.gpr .x20=a+168 ∧ t.gpr .x21=b+168 := by
  have slotC : (X2.callR (p+1536)).Contains (p+BitVec.ofNat 64 1664) 8 := by
    have h := Offset.contains_base (p+BitVec.ofNat 64 1536) (d := 128) (n := 8) (k := 136) (by decide) (by decide)
    rwa [BitVec.add_assoc,←BitVec.ofNat_add] at h
  refine linked_ok (rs := [.x6,.x7,.x20,.x21]) (P := fun t =>
      Frame [rateR21 a,rateR21 b,X2.callR (p+1536)] s.mem t.mem ∧
      Rate21 t.mem a A ∧ Rate21 t.mem b B ∧ t.gpr .x20=a+168 ∧ t.gpr .x21=b+168) hp
    (hcov _ _ ⟨_,List.mem_singleton_self _,slotC⟩) (by decide) (by decide)
    (fun u v kv mv h => by rw [mv,kv.get .x20,kv.get .x21]; exact h) fun t kt mt _ => ?_
  have fs : Frame [X2.callR (p+1536)] s.mem t.mem := by
    rw [mt]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ slotC
  have pt : PairAt t.mem p A B := fun i hi => by
    rw [fs.read (pair_contains p hi) (fun r hr => by rw [List.mem_singleton.mp hr]; exact hpw) (by decide)]
    exact pair i hi
  refine WP.mono (tail_ok ((kt.get .x19).trans hp) ((kt.get .x20).trans ha) ((kt.get .x21).trans hb) pt
    (fun i hi => by rw [kt.rd,kt.wr]; exact hin i hi) (fun i hi => by rw [kt.wr]; exact hwa i hi)
    (fun i hi => by rw [kt.wr]; exact hwb i hi) hd hpa hpb) fun u ⟨ku,fu,ru⟩ =>
    ⟨ku,?_,(fs.mono (by simp)).trans (fu.mono (by simp)),ru⟩
  exact fu.readW (r := X2.callR (p+1536)) slotC (by
    intro r hr; simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl; exact hca; exact hcb) (by decide)

/-- A main squeeze absorbing nothing. -/
theorem plainStep_ok {s : State} {p a b : Addr} {A B : Spec.Sha3.State}
    (hp : s.gpr .x19=p) (ha : s.gpr .x20=a) (hb : s.gpr .x21=b)
    (pair : PairAt s.mem p A B)
    (hin : ∀i<25,InRegions (s.rd++s.wr) (wordAddr p i) 16)
    (hwa : ∀i<21,InRegions s.wr (outAddr a i) 8)
    (hwb : ∀i<21,InRegions s.wr (outAddr b i) 8)
    (hd : (rateR21 a).Disjoint (rateR21 b))
    (hpa : (pairR p).Disjoint (rateR21 a)) (hpb : (pairR p).Disjoint (rateR21 b))
    (hpw : (pairR p).Disjoint (X2.callR (p+1536)))
    (hca : (X2.callR (p+1536)).Disjoint (rateR21 a)) (hcb : (X2.callR (p+1536)).Disjoint (rateR21 b))
    (hcov : Covers [pairR p,X2.callR (p+1536)] s.wr) :
    WP isa (Impl.MlKem.AArch64.Paired.plainStep sha3) s fun t =>
      Keep (blockRegs++([.x20,.x21] : List Reg)) s t ∧ PairAt t.mem p (Spec.Sha3.keccakF A) (Spec.Sha3.keccakF B) ∧
      Rate21 t.mem a (Spec.Sha3.keccakF A) ∧ Rate21 t.mem b (Spec.Sha3.keccakF B) ∧
      Frame [pairR p,rateR21 a,rateR21 b,X2.callR (p+1536)] s.mem t.mem ∧
      t.gpr .x20=a+168 ∧ t.gpr .x21=b+168 := by
  refine WP.seq (WP.mono (X2.callAny_ok sha3 (by decide) (by decide) (by decide) (by decide) (by decide)
    hp (by rw [hp]; rfl) hpw pair hcov) fun u ⟨hu,vu,fu,pu⟩ => ?_)
  have ku : Keep blockRegs s u := ⟨hu.gpr,hu.rd,hu.wr,hu.sp,vu⟩
  refine WP.mono (squeezeTailCall_ok ((ku.get .x19).trans hp) ((ku.get .x20).trans ha)
    ((ku.get .x21).trans hb) pu (fun i hi => by rw [ku.rd,ku.wr]; exact hin i hi)
    (fun i hi => by rw [ku.wr]; exact hwa i hi) (fun i hi => by rw [ku.wr]; exact hwb i hi)
    hd hpa hpb hpw hca hcb (by
      rw [ku.wr]; intro x n ⟨r,hr,hh⟩
      exact hcov x n ⟨r,by rw [List.mem_singleton.mp hr]; simp,hh⟩)) fun t ⟨kt,ft,at',bt,t20,t21⟩ => ?_
  refine ⟨(ku.trans kt).mono (by decide),fun i hi => ?_,at',bt,
    (fu.mono (by simp)).trans (ft.mono (by simp)),t20,t21⟩
  rw [ft.read (pair_contains p hi) (by
    intro r hr; simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl; exact hpa; exact hpb; exact hpw) (by decide)]
  exact pu i hi

def squeezeBody (sha3 : Bool) : Prog isa :=
 .seq (Impl.MlKem.AArch64.Paired.plainStep sha3) (.block [.subImm .x .x22 .x22 1])

theorem squeezeStep_ok {s : State} {p a b : Addr} {A B : Spec.Sha3.State}
    (hp : s.gpr .x19=p) (ha : s.gpr .x20=a) (hb : s.gpr .x21=b)
    (pair : PairAt s.mem p A B)
    (hin : ∀i<25,InRegions (s.rd++s.wr) (wordAddr p i) 16)
    (hwa : ∀i<21,InRegions s.wr (outAddr a i) 8)
    (hwb : ∀i<21,InRegions s.wr (outAddr b i) 8)
    (hd : (rateR21 a).Disjoint (rateR21 b))
    (hpa : (pairR p).Disjoint (rateR21 a)) (hpb : (pairR p).Disjoint (rateR21 b))
    (hpw : (pairR p).Disjoint (X2.callR (p+1536)))
    (hca : (X2.callR (p+1536)).Disjoint (rateR21 a)) (hcb : (X2.callR (p+1536)).Disjoint (rateR21 b))
    (hcov : Covers [pairR p,X2.callR (p+1536)] s.wr) :
    WP isa (squeezeBody sha3) s fun t =>
      Keep squeezeRegs s t ∧ PairAt t.mem p (Spec.Sha3.keccakF A) (Spec.Sha3.keccakF B) ∧
      Rate21 t.mem a (Spec.Sha3.keccakF A) ∧ Rate21 t.mem b (Spec.Sha3.keccakF B) ∧
      Frame [pairR p,rateR21 a,rateR21 b,X2.callR (p+1536)] s.mem t.mem ∧
      t.gpr .x20=a+168 ∧ t.gpr .x21=b+168 ∧ t.gpr .x22=s.gpr .x22-1 := by
  refine WP.seq (WP.mono (plainStep_ok (sha3 := sha3) hp ha hb pair hin hwa hwb hd hpa hpb hpw hca hcb hcov)
    fun v ⟨kv,pv,av,bv,fv,v20,v21⟩ => wp_subImm (by decide) fun t ht et => wp_nil ?_)
  refine ⟨(kv.trans ht.keep).mono (by simp [squeezeRegs]),?_,?_,?_,?_,
    (ht.get .x20).trans v20,(ht.get .x21).trans v21,?_⟩
  · rw [ht.mem]; exact pv
  · rw [ht.mem]; exact av
  · rw [ht.mem]; exact bv
  · rw [ht.mem]; exact fv
  · rw [et,kv.get .x22]; rfl

end VG.Proof.MlKem.AArch64.Paired
end

end

@[expose] public section
namespace VG.Proof.MlKem.AArch64.Paired
variable {sha3 : Bool}
open VG VG.AArch64
open VG.Proof.Sha3.AArch64.Neon
open VG.Proof.Sha3 (iterF iterF_succ)

def streamR (a : Addr) : Region := ⟨a,504⟩
def blockAt (a : Addr) (j : Nat) : Addr := a+BitVec.ofNat 64 (168*j)
def Blocks (m : Mem) (a : Addr) (k : Nat) (A : Spec.Sha3.State) : Prop :=
 ∀j<k, Rate21 m (blockAt a j) (iterF (j+1) A)

theorem block_sub (a : Addr) {j : Nat} (hj : j<3) :
    Region.Sub (rateR21 (blockAt a j)) (streamR a) :=
  Offset.sub_base a (by omega_using [hj])

def squeezeWrites (p a b : Addr) : List Region := [pairR p,streamR a,streamR b,X2.callR (p+1536)]

structure SInv (initial : State) (p a b : Addr) (A B : Spec.Sha3.State) (k : Nat) (s : State) : Prop where
  keep : Keep squeezeRegs initial s
  pair : PairAt s.mem p (iterF k A) (iterF k B)
  ptr : s.gpr .x19=p
  pa : s.gpr .x20=blockAt a k
  pb : s.gpr .x21=blockAt b k
  count : (s.gpr .x22).toNat=3-k
  frame : Frame (squeezeWrites p a b) initial.mem s.mem
  oa : Blocks s.mem a k A
  ob : Blocks s.mem b k B

theorem extend_blocks {m m' : Mem} {p a b : Addr} {A : Spec.Sha3.State} {k : Nat} (hk : k<3)
    (old : Blocks m a k A) (new : Rate21 m' (blockAt a k) (iterF (k+1) A))
    (hf : Frame [pairR p,rateR21 (blockAt a k),rateR21 (blockAt b k),X2.callR (p+1536)] m m')
    (hpa : (pairR p).Disjoint (streamR a)) (hab : (streamR a).Disjoint (streamR b))
    (hwa : (X2.callR (p+1536)).Disjoint (streamR a)) : Blocks m' a (k+1) A := by
  intro j hj
  by_cases he : j=k
  · subst j; exact new
  · have hjk : j<k := by omega_using [hj, he]
    intro i hi
    have hc : (rateR21 (blockAt a j)).Contains (outAddr (blockAt a j) i) 8 :=
      Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi])
    rw [hf.readW hc (by
        intro r hr; simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact (hpa.sub_right (block_sub a (by omega_using [hk, hj]))).symm
        · exact Offset.disjoint a (Or.inl (by omega_using [hj, he])) (by omega_using [hk, hj]) (by omega_using [hk])
        · exact (hab.sub_left (block_sub a (by omega_using [hk, hj]))).sub_right (block_sub b hk)
        · exact (hwa.sub_right (block_sub a (by omega_using [hk, hj]))).symm) (by decide)]
    exact old j hjk i hi

theorem squeeze_ok {s : State} {p a b : Addr} {A B : Spec.Sha3.State}
    (hp : s.gpr .x19=p) (ha : s.gpr .x20=a) (hb : s.gpr .x21=b) (hcount : (s.gpr .x22).toNat=3)
    (pair : PairAt s.mem p A B)
    (hin : ∀i<25,InRegions (s.rd++s.wr) (wordAddr p i) 16)
    (hwa : ∀j<3,∀i<21,InRegions s.wr (outAddr (blockAt a j) i) 8)
    (hwb : ∀j<3,∀i<21,InRegions s.wr (outAddr (blockAt b j) i) 8)
    (hab : (streamR a).Disjoint (streamR b))
    (hpa : (pairR p).Disjoint (streamR a)) (hpb : (pairR p).Disjoint (streamR b))
    (hwa' : (X2.callR (p+1536)).Disjoint (streamR a))
    (hwb' : (X2.callR (p+1536)).Disjoint (streamR b))
    (hpw : (pairR p).Disjoint (X2.callR (p+1536)))
    (hcov : Covers [pairR p,X2.callR (p+1536)] s.wr) :
    WP isa (Impl.MlKem.AArch64.Paired.squeeze sha3) s (SInv s p a b A B 3) := by
  apply count_loop (by decide : 0<3) (SInv s p a b A B)
  · intro k hk t h
    refine WP.mono (squeezeStep_ok (sha3 := sha3) h.ptr h.pa h.pb h.pair
      (fun i hi => by rw [h.keep.rd,h.keep.wr]; exact hin i hi)
      (fun i hi => by rw [h.keep.wr]; exact hwa k hk i hi)
      (fun i hi => by rw [h.keep.wr]; exact hwb k hk i hi)
      ((hab.sub_left (block_sub a hk)).sub_right (block_sub b hk))
      (hpa.sub_right (block_sub a hk)) (hpb.sub_right (block_sub b hk)) hpw
      (hwa'.sub_right (block_sub a hk)) (hwb'.sub_right (block_sub b hk))
      (by rw [h.keep.wr]; exact hcov)) fun u ⟨ku,pu,au,bu,fu,ua,ub,uc⟩ => ?_
    have count : (u.gpr .x22).toNat=3-(k+1) := by
      rw [uc,toNat_sub_n (by rw [h.count]; change 1≤3-k; omega_using [hk]),h.count]
      change 3-k-1=3-(k+1); omega_using []
    refine ⟨⟨(h.keep.trans ku).mono (by simp),?_,?_,?_,?_,count,?_,?_,?_⟩,by rw [count]; omega_using [hk]⟩
    · simpa only [iterF_succ] using pu
    · rw [ku.gpr .x19 (by decide),h.ptr]
    · rw [ua]; change a+BitVec.ofNat 64 (168*k)+BitVec.ofNat 64 168 = _
      rw [BitVec.add_assoc,← BitVec.ofNat_add]; congr 2
    · rw [ub]; change b+BitVec.ofNat 64 (168*k)+BitVec.ofNat 64 168 = _
      rw [BitVec.add_assoc,← BitVec.ofNat_add]; congr 2
    · exact h.frame.trans (fu.sub (by
        intro r hr; simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact ⟨pairR p,by simp [squeezeWrites],fun _ h => h⟩
        · exact ⟨streamR a,by simp [squeezeWrites],block_sub a hk⟩
        · exact ⟨streamR b,by simp [squeezeWrites],block_sub b hk⟩
        · exact ⟨X2.callR (p+1536),by simp [squeezeWrites],fun _ h => h⟩))
    · exact extend_blocks hk h.oa (by simpa only [iterF_succ] using au) fu hpa hab hwa'
    · apply extend_blocks hk h.ob (by simpa only [iterF_succ] using bu) _ hpb hab.symm hwb'
      exact fu.mono (by
        intro r hr; simp only [List.mem_cons,List.not_mem_nil,or_false] at hr ⊢
        rcases hr with h | h | h | h <;> simp [h])
  · exact ⟨⟨fun _ _ => rfl,rfl,rfl,rfl,fun _ _ => rfl⟩,pair,hp,
      by simpa [blockAt] using ha,by simpa [blockAt] using hb,hcount,Frame.refl _ _,
      fun j hj => by omega,fun j hj => by omega⟩

end VG.Proof.MlKem.AArch64.Paired
