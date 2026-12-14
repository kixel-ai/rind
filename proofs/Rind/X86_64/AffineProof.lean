module
public import Rind.X86_64.AffineEntry
public import Rind.X86_64.AffineTrace
@[expose] public section

/-! Full System V executions, including aliasing, static reads and all
seventeen calls. Both variants have the same functional specification. -/

namespace rind.x86_64.affine
open VG VG.X86_64 Rind.X86_64.Affine
open rind.x86_64.mul4x (wa others_mxcsr FrameX)

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

theorem release {s a t : S} {c : Context} {v : Slots} (l : Layout s c)
    (h : Active c v false a) (f : FrameX a t [.rdi]) {d : Words × Words × Words}
    (m : t.vg.mem = writes a.vg.mem (s.vg.gpr .rdi) d)
    (result : Correct (values (triple s.vg.mem (s.vg.gpr .rdi))) (pair s.vg.mem (s.vg.gpr .rdx)) (values d)) :
    ∃ u, (∃ tr, execBlock I (finish.drop 67) t = some (u,tr)) ∧ Post s u := by
  let p := s.vg.gpr .rdi
  let sp := s.vg.gpr .rsp
  have hl : s.lo.toNat + 544 ≤ sp.toNat := l.pre.lo
  have hs : sp.toNat + 8 ≤ 2^64 := l.pre.sp
  obtain ⟨wp,sep⟩ : Outside p 96 sp := l.pre.outP
  have sp' : t.vg.gpr .rsp = sp - 536 := (f.gpr _ (by decide)).trans (Eq.trans h.sp l.base)
  have wr : t.vg.wr = ⟨sp - 536,544⟩ :: c.rest := by rw [f.wr,h.wr,l.base]; rfl
  obtain ⟨keep,out⟩ := writes_ok a.vg.mem p d
  rw [← m] at keep out
  have saved : Saved s sp t.vg.mem := by
    intro y hy
    rw [keep y (by bv_omega),h.mem y (by rw [l.fp]; change 488 ≤ (y - (sp - 544)).toNat; bv_omega),l.mem]
  obtain ⟨u,e,spu,r15,r14,r13,r12,bp,bx,wu,rd,mx,k⟩ := restore s t sp c.rest (by omega) sp' wr saved
  have mem (y : Addr) (hy : 96 ≤ (y - p).toNat) (hr : 544 ≤ (y - (sp - 544)).toNat) :
      u.vg.mem y = s.vg.mem y := by
    rw [k y (by bv_omega),keep y hy,l.keep h y (by rw [l.fp]; exact hr)]
  refine ⟨u,e,mem,⟨?_,?_,?_⟩,wu.trans l.wr.symm,rd.trans (f.rd.trans (h.rd.trans l.rd)),?_⟩
  · intro r hr
    simp only [calleeSaved, List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact bx
    · exact bp
    · exact spu
    · exact r12
    · exact r13
    · exact r14
    · exact r15
  · change u.vg.mem.readW sp 64 = s.vg.mem.readW sp 64
    apply same_read
    intro i hi
    apply mem <;> bv_omega
  · rw [mx, others_mxcsr f.others,h.mx,l.mx]
  · have same (i : Nat) (hi : i ≤ 8) : load u.vg.mem (wa p i) = load t.vg.mem (wa p i) := by
      apply same_load
      intro j hj
      apply k
      simp only [wa,BitVec.toNat_add,BitVec.toNat_mul,BitVec.toNat_sub,BitVec.toNat_ofNat,show (536 : W).toNat = 536 from rfl]
      omega
    have eq : triple u.vg.mem p = d := by
      have first := same 0 (by decide)
      rw [mul4x.wa_zero] at first
      rw [triple,first,same 4 (by decide),same 8 (by decide)]
      exact out
    rwa [show triple u.vg.mem (s.vg.gpr .rdi) = d from eq]

theorem finish_ok {s t : S} {c : Context} {v : Slots} (adx : Bool) (l : Layout s c)
    (inp : Inputs s v) (h : Active c v false t) (masks : Masks s v t)
    (body : coords v = compute adx (v 10) (v 11) (v 12) (v 13) (v 14)) :
    ∃ u, (∃ tr, Exec I (.block finish) t tr u) ∧ Post s u := by
  obtain ⟨rk,_,_,k1⟩ := l.table h
  have ak : c.poly.toNat % 16 = 0 := by rw [Context.poly,l.syms]; exact l.pre.alignK
  obtain ⟨a,ea,f,m⟩ := stores_ok t c.base (s.vg.gpr .rdi) c.poly h.region
    (by rw [h.wr]; exact List.mem_cons_of_mem _ l.out) rk l.align ak c.bound l.pre.outP.1
    (l.sep l.pre.outP) h.sp masks.target (by rw [h.syms]; rfl) k1 _ _ masks.z masks.uv
  have slot := h.slots
  simp only [Context.slot] at slot
  rw [show load t.vg.mem (wa c.base 40) = v 10 from slot 10 (by decide),
      show load t.vg.mem (wa c.base 44) = v 11 from slot 11 (by decide),
      show load t.vg.mem (wa c.base 48) = v 12 from slot 12 (by decide),
      show load t.vg.mem (wa c.base 52) = v 13 from slot 13 (by decide),
      show load t.vg.mem (wa c.base 56) = v 14 from slot 14 (by decide),
      show load t.vg.mem (wa c.base 28) = v 7 from slot 7 (by decide),
      show load t.vg.mem (wa c.base 32) = v 8 from slot 8 (by decide),
      show load t.vg.mem (wa c.base 36) = v 9 from slot 9 (by decide),← coords,body] at m
  obtain ⟨u,eu,post⟩ := release l h f m (by
    rw [triple,pair,← inp.x,← inp.y,← inp.z,← inp.u,← inp.w]
    exact choose_ok adx _ _ _ _ _)
  obtain ⟨tr,run⟩ := append_run ea eu
  rw [← stores_split] at run
  exact ⟨u,⟨tr,.block run⟩,post⟩

theorem correct (adx : Bool) (s : S) (h : Pre s) : ∃ tr u, Exec I (prog adx) s tr u ∧ Post s u := by
  obtain ⟨c,v,a,l,inp,ea,ha,pa,m⟩ := begin_ok adx s h
  obtain ⟨t,w,et,ht,xmm,out,x,y,z,u,v'⟩ := middle_ok adx v ha l.helpers pa
  have iw : Inputs s w := ⟨x.trans inp.x,y.trans inp.y,z.trans inp.z,u.trans inp.u,v'.trans inp.w⟩
  have mw : Masks s w t := by
    constructor <;> simp only [xmm,z,u,v',m.target,m.z,m.uv]
  obtain ⟨b,eb,post⟩ := finish_ok adx l iw ht mw (by rw [x,y,z,u,v']; exact out)
  obtain ⟨tr,run⟩ := ea (et eb)
  exact ⟨tr,b,run,post⟩

theorem affine_correct :
    (∀ s, Pre s → ∃ tr t, Exec I (prog false) s tr t ∧ Post s t) ∧
    ConstantTime I Pre Public (prog false) ∧ ∃ s, Pre s :=
  ⟨correct false, constant_time false Pre, witness, pre_witness⟩

theorem affinex_correct :
    (∀ s, Pre s → ∃ tr t, Exec I (prog true) s tr t ∧ Post s t) ∧
    ConstantTime I Pre Public (prog true) ∧ ∃ s, Pre s :=
  ⟨correct true, constant_time true Pre, witness, pre_witness⟩

end rind.x86_64.affine

/-- info: 'rind.x86_64.affine.affine_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.affine.affine_correct

/-- info: 'rind.x86_64.affine.affinex_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.affine.affinex_correct
