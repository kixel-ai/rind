module

public import VerifiedGarbage.Proof.MlKem.AArch64.Paired.InitCall
public import VerifiedGarbage.Proof.MlKem.AArch64.Lay
public import VerifiedGarbage.Proof.MlKem.AArch64.Paired.Squeeze
import VerifiedGarbage.Proof.MlKem.AArch64.Noise.Cover
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.MlKem.AArch64.HashProof
import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved
import VerifiedGarbage.Proof.Framework.Block

/-! # Saved-register initialization and the first three matrix blocks -/
@[expose] public section
namespace VG.Proof.MlKem.AArch64.Paired
variable {sha3 : Bool}
open VG VG.AArch64
open VG.Proof.Sha3.AArch64.Neon
open VG.Proof.Sha3 (iterF)

/-- `pairInit`: the states and the streams' pointers. -/
theorem pairInit_ok {s : State} {p seed : Addr} {a b k : Nat}
    (hp : s.gpr .x19=p) (ha : s.gpr .x8=seed)
    (h9 : s.gpr .x9=(BitVec.ofNat 16 (a%k+256*(a/k))).setWidth 64)
    (h10 : s.gpr .x10=(BitVec.ofNat 16 (b%k+256*(b/k))).setWidth 64)
    (hin : ∀ j<4, InRegions (s.rd++s.wr) (seed+BitVec.ofNat 64 (8*j)) 8)
    (hw : ∀ j<25, InRegions s.wr (wordAddr p j) 16)
    (hsep : (Region.mk seed 32).Disjoint (pairR p)) :
    WP isa (.block Impl.MlKem.AArch64.Paired.pairInit) s fun t =>
      Keep [.x6,.x9,.x10,.x20,.x21,.x22] s t ∧ Frame [pairR p] s.mem t.mem ∧
      t.gpr .x20=p+400 ∧ t.gpr .x21=p+904 ∧ t.gpr .x22=3 ∧
      PairAt t.mem p (seedState s.mem seed a k) (seedState s.mem seed b k) := by
  unfold Impl.MlKem.AArch64.Paired.pairInit
  rw [WP.block_append_iff]
  refine WP.mono (WP.preservedV (pairStates_ok hp ha h9 h10 hin hw hsep) (hc := by rfl)) fun z ⟨⟨kz,fz,pz⟩,vz⟩ => ?_
  refine wp_addImm (by decide) fun y hy ey => wp_addImm (by decide) fun q hq eq => wp_movz fun t ht et => wp_nil ?_
  have ksz : Keep [.x6,.x9,.x10] s z := ⟨kz.gpr,kz.rd,kz.wr,kz.sp,vz⟩
  have hm : t.mem=z.mem := ht.mem.trans (hq.mem.trans hy.mem)
  have h19 : z.gpr .x19=p := (kz.gpr .x19 (by simp)).trans hp
  refine ⟨(((ksz.trans hy.keep).trans hq.keep).trans ht.keep).mono (by simp),by rw [hm]; exact fz,?_,?_,?_,
    by rw [hm]; exact pz⟩
  · rw [ht.get .x20,hq.get .x20,ey,h19]; rfl
  · rw [ht.get .x21,eq,hy.get .x19,h19]; rfl
  · rw [et]; rfl

def initCallRegs : List Reg := [.x2,.x19,.x20,.x21,.x22,.x6,.x8,.x9,.x10,.x16,.x17]

/-- The call of `pairInit`, with the registers saved before it (as `init_ok`). -/
theorem initCall_ok {s : State} {p seed : Addr} {ss sb a b k : Nat}
    (hss : ss < 65536) (hsb : sb+32≤32768)
    (hp : s.gpr .x28+BitVec.ofNat 64 ss=p) (ha : s.gpr .x28+BitVec.ofNat 64 sb=seed)
    (hin : ∀j<4, InRegions (s.rd++s.wr) (seed+BitVec.ofNat 64 (8*j)) 8)
    (hc : Covers [⟨p,2048⟩] s.wr) (hsep : (Region.mk seed 32).Disjoint ⟨p,2048⟩) :
    WP isa (Impl.MlKem.AArch64.Paired.initCall sb ss a b k) s fun t =>
      Keep initCallRegs s t ∧ Frame [⟨p,2048⟩] s.mem t.mem ∧ Noise.Saved p s t.mem ∧
      t.gpr .x19=p ∧ t.gpr .x20=p+400 ∧ t.gpr .x21=p+904 ∧ t.gpr .x22=3 ∧
      PairAt t.mem p (seedState s.mem seed a k) (seedState s.mem seed b k) := by
  have iw {o l : Nat} (h : o+l≤2048) := Noise.inScratch hc h (by decide)
  have sub {o n : Nat} (h : o+n≤2048) : Region.Sub ⟨p+BitVec.ofNat 64 o,n⟩ ⟨p,2048⟩ := Offset.sub_base p h
  have subP : Region.Sub (pairR p) ⟨p,2048⟩ := Region.sub_prefix (by decide : 400≤2048)
  have prep : WP isa (.block (Impl.MlKem.AArch64.ptrTo .x2 .x28 ss ++
      ((Impl.MlKem.AArch64.Paired.saved.zipIdx.map fun (r,i) => .str .x r .x2 (1800+8*i)) ++
      (Impl.MlKem.AArch64.mov .x19 .x2 :: (Impl.MlKem.AArch64.ptrTo .x8 .x28 sb ++
        [.movz .x .x9 (BitVec.ofNat 16 ((a%k)+256*(a/k))) 0,
          .movz .x .x10 (BitVec.ofNat 16 ((b%k)+256*(b/k))) 0]))))) s fun w =>
      Keep [.x2,.x19,.x8,.x9,.x10] s w ∧ Frame [Noise.savedR p] s.mem w.mem ∧ Noise.Saved p s w.mem ∧
      w.gpr .x19=p ∧ w.gpr .x8=seed ∧ w.gpr .x9=(BitVec.ofNat 16 (a%k+256*(a/k))).setWidth 64 ∧
      w.gpr .x10=(BitVec.ofNat 16 (b%k+256*(b/k))).setWidth 64 := by
    refine wp_ptrTo (by decide) hss fun u hu eu => ?_
    rw [WP.block_append_iff]
    refine WP.mono (Noise.saves_ok (p := p) (by rw [eu]; exact hp)
      (fun j hj => by rw [hu.wr]; exact iw (by omega_using [hj]))) fun v ⟨kv,sv,fv⟩ => ?_
    refine wp_mov fun x hx ex => wp_ptrTo (by decide) (by omega_using [hsb]) fun y hy ey =>
      wp_movz fun z hz ez => wp_movz fun w hw ew => wp_nil ?_
    have hm : w.mem=v.mem := hw.mem.trans (hz.mem.trans (hy.mem.trans hx.mem))
    refine ⟨(((((hu.keep.trans kv).trans hx.keep).trans hy.keep).trans hz.keep).trans hw.keep).mono (by simp),?_,?_,?_,?_,?_,?_⟩
    · rw [hm]; rw [hu.mem] at fv; exact fv
    · rw [hm]; intro j hj
      rw [sv j hj,hu.get _ (by rcases (by omega_using [hj] : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5) with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)]
    · rw [hw.get .x19,hz.get .x19,hy.get .x19,ex,kv.get .x2,eu]; exact hp
    · rw [hw.get .x8,hz.get .x8,ey,hx.get .x28,kv.get .x28,hu.get .x28]; exact ha
    · rw [hw.get .x9,ez]
    · rw [ew]
  refine WP.seq (WP.mono prep fun w ⟨kw,fw,sw,w19,w8,w9,w10⟩ => ?_)
  refine WP.mono (linked_ok (rs := [.x6,.x9,.x10,.x20,.x21,.x22]) (P := fun t =>
      Frame [⟨p,2048⟩] s.mem t.mem ∧ Noise.Saved p s t.mem ∧
      t.gpr .x19=p ∧ t.gpr .x20=p+400 ∧ t.gpr .x21=p+904 ∧ t.gpr .x22=3 ∧
      PairAt t.mem p (seedState s.mem seed a k) (seedState s.mem seed b k))
    w19 (by rw [kw.wr]; exact iw (by decide)) (by decide) (by decide)
    (fun u v kv mv h => by rw [mv,kv.get .x19,kv.get .x20,kv.get .x21,kv.get .x22]; exact h)
    fun e ke me _ => ?_) fun t ⟨kt,ft⟩ => ⟨(kw.trans kt).mono (by decide),ft⟩
  have fe : Frame [linkSlot p] w.mem e.mem := by
    rw [me]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  have fse : Frame [Noise.savedR p,linkSlot p] s.mem e.mem := (fw.mono (by simp)).trans (fe.mono (by simp))
  have se (n : Nat) : seedState e.mem seed n k=seedState s.mem seed n k := seedState_frame fse (by
    intro r hr; simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · exact hsep.sub_right (sub (by decide))
    · exact hsep.sub_right (sub (by decide))) n k
  refine WP.mono (pairInit_ok (a := a) (b := b) (k := k) ((ke.get .x19).trans w19) ((ke.get .x8).trans w8)
    ((ke.get .x9).trans w9) ((ke.get .x10).trans w10)
    (fun j hj => by rw [ke.rd,ke.wr,kw.rd,kw.wr]; exact hin j hj)
    (fun j hj => by rw [ke.wr,kw.wr]; exact iw (by omega_using [hj] : 16*j+16≤2048))
    (hsep.sub_right subP)) fun t ⟨kt,ft,t20,t21,t22,pt⟩ => ?_
  rw [se,se] at pt
  refine ⟨kt,ft.readW (r := linkSlot p) (Region.contains_self _ _) (by
      intro r hr; rw [List.mem_singleton.mp hr]
      exact Offset.disjoint_base p (by decide) (by decide)) (by decide),?_,?_,
    (kt.get .x19).trans ((ke.get .x19).trans w19),t20,t21,t22,pt⟩
  · refine (fse.sub fun r hr => ?_).trans (ft.sub fun r hr => ?_)
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl
      · exact ⟨⟨p,2048⟩,by simp,sub (by decide)⟩
      · exact ⟨⟨p,2048⟩,by simp,sub (by decide)⟩
    · rw [List.mem_singleton.mp hr]; exact ⟨⟨p,2048⟩,by simp,subP⟩
  · exact (sw.frame fe (by
      intro r hr; rw [List.mem_singleton.mp hr]
      exact Offset.disjoint p (by decide) (by decide) (by decide))).frame ft (by
      intro r hr; rw [List.mem_singleton.mp hr]
      exact Offset.disjoint_base p (by decide) (by decide))

def startRegs : List Reg := initRegs++squeezeRegs

theorem start_ok {s : State} {p seed : Addr} {sb ss a b k : Nat}
    (hss : ss<65536) (hsb : sb+32≤32768) (h8 : sb%8=0)
    (hp : s.gpr .x28+BitVec.ofNat 64 ss=p)
    (ha : s.gpr .x28+BitVec.ofNat 64 sb=seed)
    (hin : ∀j<4, InRegions (s.rd++s.wr) (seed+BitVec.ofNat 64 (8*j)) 8)
    (hc : Covers [⟨p,2048⟩] s.wr)
    (hsep : (Region.mk seed 32).Disjoint ⟨p,2048⟩) :
    WP isa (.seq (.block (Impl.MlKem.AArch64.Paired.init sb ss a b k)) (Impl.MlKem.AArch64.Paired.squeeze sha3)) s fun t =>
      Keep startRegs s t ∧ Frame [⟨p,2048⟩] s.mem t.mem ∧ Noise.Saved p s t.mem ∧
      t.gpr .x19=p ∧ t.gpr .x22=0 ∧
      PairAt t.mem p (iterF 3 (seedState s.mem seed a k)) (iterF 3 (seedState s.mem seed b k)) ∧
      Blocks t.mem (p+400) 3 (seedState s.mem seed a k) ∧
      Blocks t.mem (p+904) 3 (seedState s.mem seed b k) := by
  have iw {o l : Nat} (h : o+l≤2048) := Noise.inScratch hc h (by decide)
  refine WP.seq (WP.mono (init_ok hss hsb h8 hp ha hin
    (fun j hj => iw (by omega_using [hj])) (fun j hj => iw (by omega_using [hj]))
    (hsep.sub_right (Offset.sub_base p (by decide)))
    (hsep.sub_right (Region.sub_prefix (by decide : 400≤2048)))
    (Offset.disjoint_base p (by decide) (by decide))) fun u ⟨ku,fu,sv,h19,h20,h21,h22,pair⟩ => ?_)
  refine WP.mono (squeeze_ok (sha3 := sha3) h19 h20 h21 (by rw [h22]; rfl) pair
    (fun i hi => by
      rw [ku.rd,ku.wr]
      obtain ⟨r,hr,hh⟩ := iw (by omega_using [hi] : 16*i+16≤2048)
      exact ⟨r,List.mem_append_right _ hr,hh⟩)
    (fun j hj i hi => by
      rw [ku.wr]; change InRegions s.wr ((p+BitVec.ofNat 64 400+BitVec.ofNat 64 (168*j))+BitVec.ofNat 64 (8*i)) 8
      rw [BitVec.add_assoc,BitVec.add_assoc,← BitVec.ofNat_add,← BitVec.ofNat_add]
      exact iw (by omega_using [hj, hi]))
    (fun j hj i hi => by
      rw [ku.wr]; change InRegions s.wr ((p+BitVec.ofNat 64 904+BitVec.ofNat 64 (168*j))+BitVec.ofNat 64 (8*i)) 8
      rw [BitVec.add_assoc,BitVec.add_assoc,← BitVec.ofNat_add,← BitVec.ofNat_add]
      exact iw (by omega_using [hj, hi]))
    (Offset.disjoint p (by decide) (by decide) (by decide))
    (Offset.base_disjoint p (by decide) (by decide))
    (Offset.base_disjoint p (by decide) (by decide))
    (Offset.disjoint p (by decide) (by decide) (by decide))
    (Offset.disjoint p (by decide) (by decide) (by decide))
    (Offset.base_disjoint p (by decide) (by decide))
    (by
      rw [ku.wr]
      have ha : Covers [pairR p] s.wr := by
        simpa only [BitVec.add_zero,pairR] using (Noise.coversScratch (off := 0) (len := 400) hc (by decide))
      exact Noise.coversTwo ha (Noise.coversScratch (off := 1536) (len := 136) hc (by decide)))) fun t ht => ?_
  refine ⟨(ku.trans ht.keep),?_,?_,ht.ptr,?_,ht.pair,ht.oa,ht.ob⟩
  · have fi : Frame [⟨p,2048⟩] s.mem u.mem := fu.sub (by
      intro r hr; simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨⟨p,2048⟩,by simp,Offset.sub_base p (by decide)⟩
      · exact ⟨⟨p,2048⟩,by simp,Region.sub_prefix (by decide : 400≤2048)⟩)
    exact fi.trans (ht.frame.sub (by
      intro r hr; simp only [squeezeWrites,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact ⟨⟨p,2048⟩,by simp,Region.sub_prefix (by decide : 400≤2048)⟩
      · exact ⟨⟨p,2048⟩,by simp,Offset.sub_base p (by decide)⟩
      · exact ⟨⟨p,2048⟩,by simp,Offset.sub_base p (by decide)⟩
      · exact ⟨⟨p,2048⟩,by simp,Offset.sub_base p (by decide)⟩))
  · apply sv.frame ht.frame
    intro r hr; simp only [squeezeWrites,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact Offset.disjoint_base p (by decide) (by decide)
    · exact Offset.disjoint p (by decide) (by decide) (by decide)
    · exact Offset.disjoint p (by decide) (by decide) (by decide)
    · exact Offset.disjoint p (by decide) (by decide) (by decide)
  · apply BitVec.eq_of_toNat_eq; exact ht.count

end VG.Proof.MlKem.AArch64.Paired
