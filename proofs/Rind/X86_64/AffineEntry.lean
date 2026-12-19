module
public import Rind.X86_64.AffineFrame
public import Rind.X86_64.AffineStores
@[expose] public section

/-! From entry through the first product. The first two calls read the
original operands after the stack copies and pointer spill. -/

namespace rind.x86_64.affine
open VG VG.X86_64 Rind.X86_64.Affine rind.x86_64.asm
open rind.x86_64.mul4x (wa others_mxcsr)

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

structure Layout (s : S) (c : Context) : Prop where
  pre : Pre s
  base : c.base = s.vg.gpr .rsp - 536
  wr : s.vg.wr = ⟨s.vg.gpr .rsp,8⟩ :: c.rest
  out : ⟨s.vg.gpr .rdi,96⟩ ∈ c.rest
  rd : c.snapshot.vg.rd = s.vg.rd
  mx : c.snapshot.vg.mxcsr = s.vg.mxcsr
  syms : c.snapshot.vg.syms = s.vg.syms
  mem : c.snapshot.vg.mem = pushes s (s.vg.gpr .rsp)

namespace Layout
variable {s t : S} {c : Context} {v : Slots} {inner : Bool}

theorem fp (l : Layout s c) : c.fp = s.vg.gpr .rsp - 544 := by rw [Context.fp,l.base]; bv_decide

theorem align (l : Layout s c) : c.base.toNat % 16 = 0 := by
  have := l.pre.aligned
  rw [l.base]
  bv_omega

theorem sep (l : Layout s c) {a : Addr} {n : Nat} (ha : Outside a n (s.vg.gpr .rsp)) :
    a.toNat + n ≤ c.base.toNat ∨ c.base.toNat + 544 ≤ a.toNat := by
  have := l.pre.lo
  have := ha.2
  rw [l.base]; bv_omega

theorem away (l : Layout s c) {a : Addr} {n : Nat} (ha : Outside a n (s.vg.gpr .rsp))
    {y : Addr} (hy : (y - a).toNat < n) : 544 ≤ (y - c.fp).toNat := by
  have := l.pre.lo
  have := l.pre.sp
  obtain ⟨_,_⟩ := ha
  rw [l.fp]
  bv_omega

theorem keep (l : Layout s c) (h : Active c v inner t) :
    Keeps s.vg.mem t.vg.mem c.fp 544 := by
  intro y hy
  rw [h.mem y (by omega),l.mem]
  apply pushes_keep
  rw [l.fp] at hy
  bv_omega

theorem input (l : Layout s c) {a : Addr} {n : Nat} (ha : Outside a n (s.vg.gpr .rsp))
    {m : Mem} (hm : Keeps s.vg.mem m c.fp 544) (i : Nat) (hi : 8*i+32 ≤ n) :
    load m (wa a i) = load s.vg.mem (wa a i) := by
  apply same_load
  intro j hj
  apply hm
  apply l.away ha
  have := ha.1
  simp only [wa,BitVec.toNat_add, BitVec.toNat_mul,BitVec.toNat_ofNat,BitVec.toNat_sub]
  omega

theorem table (l : Layout s c) (h : Active c v inner t) :
    (⟨c.poly,200⟩ : Region) ∈ t.vg.rd ++ t.vg.wr ∧ Poly t.vg.mem c.poly := by
  rw [Context.poly,l.syms]
  have k := l.keep h
  have eq (i : Nat) (hi : i ≤ 3) : t.vg.mem.readW (wa (s.vg.syms polyName) i) 64 =
      s.vg.mem.readW (wa (s.vg.syms polyName) i) 64 :=
    congrArg Words.a (l.input l.pre.outK k i (by omega))
  rw [Poly,eq 1 (by decide),eq 3 (by decide),l.input l.pre.outK k 16 (by decide)]
  exact ⟨List.mem_append_left _ (by rw [h.rd,l.rd]; exact l.pre.static),l.pre.poly⟩

theorem helpers (l : Layout s c) : Table c := by
  intro v t h
  obtain ⟨r,a,b,_⟩ := l.table h
  exact ⟨r,a,b⟩

theorem initial_keep (l : Layout s c) : Keeps s.vg.mem c.snapshot.vg.mem c.fp 544 := by
  intro y h
  rw [l.mem]
  apply pushes_keep
  rw [l.fp] at h
  bv_omega

end Layout

structure Inputs (s : S) (v : Slots) : Prop where
  x : v 10 = load s.vg.mem (s.vg.gpr .rdi)
  y : v 11 = load s.vg.mem (wa (s.vg.gpr .rdi) 4)
  z : v 12 = load s.vg.mem (wa (s.vg.gpr .rdi) 8)
  u : v 13 = load s.vg.mem (s.vg.gpr .rdx)
  w : v 14 = load s.vg.mem (wa (s.vg.gpr .rdx) 4)

structure Copied (adx : Bool) (s : S) (c : Context) (v : Slots) (t : S) : Prop where
  active : Active c v false t
  target : t.vg.xmm .xmm0 = 0#64 ++ s.vg.gpr .rdi
  z : t.vg.xmm .xmm5 = reduceLanes (fold (v 12))
  zero : t.vg.xmm .xmm4 = 0
  uv : t.vg.xmm .xmm3 = fold (v 14) ||| fold (v 13)
  ptrZ : t.vg.gpr .rsi = ptr adx (wa (s.vg.gpr .rdi) 8)
  dst : t.vg.gpr .rdi = c.slot 1
  src : t.vg.gpr .rbx = s.vg.gpr .rdx
  sq : squareIn adx t (v 12)

theorem entry (adx : Bool) (s : S) (h : Pre s) :
    ∃ c v t, Layout s c ∧ Inputs s v ∧ (∃ tr, execBlock I (start adx) s = some (t,tr)) ∧ Copied adx s c v t := by
  obtain ⟨rest,wr,rp⟩ := h.wr
  obtain ⟨a,e,sp,w,m,g,f,lo⟩ := push_ok adx s _ _ h.lo rfl wr
  have hl := h.lo
  have hs := h.sp
  let c : Context := ⟨s.vg.gpr .rsp - 536,rest,a,by rw [lo]; bv_omega,by bv_omega⟩
  have l : Layout s c :=
    ⟨h,rfl,wr,rp,congrArg (fun x => x.2.2.2.2.2.1) f,others_mxcsr f,congrArg (fun x => x.2.2.2.2.2.2.2) f,m⟩
  obtain ⟨t,et,xt,zt,zero,uv,si,di,bx,sq,mt,ft⟩ :=
    copy_ok adx a c.base (s.vg.gpr .rdi) (s.vg.gpr .rdx)
      (by rw [w]; exact List.mem_cons_self) (by rw [w]; exact List.mem_cons_of_mem _ rp)
      (List.mem_append_left _ (l.rd ▸ h.rd : (⟨s.vg.gpr .rdx,64⟩ : Region) ∈ c.snapshot.vg.rd))
      c.bound l.align h.outQ.1 (l.sep h.outQ) sp (g _ (by decide)) ((g _ (by decide)).trans h.inplace) (g _ (by decide))
  let v : Slots := fun i => load t.vg.mem (c.slot i)
  have kv := copies_ok a.vg.mem c.base (load a.vg.mem (s.vg.gpr .rdi)) (load a.vg.mem (wa (s.vg.gpr .rdi) 4))
    (load a.vg.mem (wa (s.vg.gpr .rdi) 8)) (load a.vg.mem (s.vg.gpr .rdx)) (load a.vg.mem (wa (s.vg.gpr .rdx) 4))
  rw [← mt] at kv
  obtain ⟨keep,x,y,z,u,vv⟩ := kv
  have orig := l.initial_keep
  change Keeps s.vg.mem a.vg.mem c.fp 544 at orig
  have p0 := l.input h.outP orig 0 (by decide)
  have q0 := l.input h.outQ orig 0 (by decide)
  rw [mul4x.wa_zero] at p0 q0
  have inp : Inputs s v := ⟨x.trans p0,y.trans (l.input h.outP orig 4 (by decide)),
    z.trans (l.input h.outP orig 8 (by decide)),u.trans q0,vv.trans (l.input h.outQ orig 4 (by decide))⟩
  have run := append_run e et
  rw [List.take_append_drop] at run
  refine ⟨c,v,t,l,inp,run,⟨⟨(ft.gpr _ (by decide)).trans sp,ft.wr.trans w,ft.rd,ft.lo,
    others_mxcsr ft.others,FrameX.syms ft,keep,fun _ _ => rfl⟩,xt,?_,zero,?_,si,di,bx,?_⟩⟩
  · exact zt.trans (congrArg (fun w => reduceLanes (fold w)) z.symm)
  · exact uv.trans (congrArg₂ (fun v u => fold v ||| fold u) vv.symm u.symm)
  · rwa [show v 12 = _ from z]

structure Masks (s : S) (v : Slots) (t : S) : Prop where
  target : t.vg.xmm .xmm0 = 0#64 ++ s.vg.gpr .rdi
  z : t.vg.xmm .xmm5 = mask ((v 12).val = 0)
  uv : t.vg.xmm .xmm4 = mask (((v 13).val,(v 14).val) = (0,0))

def beginning (adx : Bool) : List (Prog I) :=
  [.block (start adx),sqrCall adx,.block (masks adx),mulCall adx]

theorem begin_ok (adx : Bool) (s : S) (h : Pre s) :
    ∃ c v t, Layout s c ∧ Inputs s v ∧ Steps s t (beginning adx) ∧ Active c (initial adx v) false t ∧
      prepared t (initial adx v 0) ∧ Masks s v t := by
  obtain ⟨c,v,a,l,inp,ea,cp⟩ := entry adx s h
  have sr : Source c v (wa (s.vg.gpr .rdi) 8) (v 12) := by
    intro u hu
    refine ⟨(l.input h.outP (l.keep hu) 8 (by decide)).trans inp.z.symm,s.vg.gpr .rdi,96,
      List.mem_append_right _ ?_,?_⟩
    · rw [hu.wr]; exact List.mem_cons_of_mem _ l.out
    · unfold wa; bv_omega
  obtain ⟨b,eb,hb,xb,ub,gb⟩ := call_sqr adx cp.active l.helpers _ _ sr 1 (by decide) cp.ptrZ cp.dst cp.sq
  have rQ : (⟨s.vg.gpr .rdx,64⟩ : Region) ∈ b.vg.rd ++ b.vg.wr :=
    List.mem_append_left _ (by rw [hb.rd,l.rd]; exact h.rd)
  obtain ⟨d,ed,xd,zd,qd,si,di,ft,md,fd⟩ := do_masks adx b c.base _ rQ hb.sp (gb.trans cp.src)
    (by rw [xb,cp.zero])
  have read {v' : Slots} {inner : Bool} {u : S} (hu : Active c v' inner u) :
      load u.vg.mem (s.vg.gpr .rdx) = v 13 := by
    have e := l.input h.outQ (l.keep hu) 0 (by decide)
    rw [mul4x.wa_zero] at e
    exact e.trans inp.u.symm
  have sq := hb.sameX fd (by decide) md
  rw [ub,read hb] at ft
  have su : Source c (put v 1 (Cross.output adx (v 12))) (s.vg.gpr .rdx) (v 13) := by
    intro u hu
    exact ⟨read hu,s.vg.gpr .rdx,64,List.mem_append_left _ (by rw [hu.rd,l.rd]; exact h.rd),
      by rw [BitVec.sub_self]; decide⟩
  have ft' : factors adx d (v 13) (put v 1 (Cross.output adx (v 12)) 1) := by
    simp only [put, ↓reduceIte]; exact ft
  obtain ⟨t,et,ht,xt,pt⟩ := call_mul adx sq l.helpers _ _ su 1 0 (by decide) (by decide)
    ((fd.gpr _ (by decide)).trans (gb.trans cp.src)) si (by rw [di,Context.slot]; exact (mul4x.wa_zero _).symm) ft'
  simp only [put, ↓reduceIte] at ht pt
  simp only [initial, put, ↓reduceIte]
  refine ⟨c,v,t,l,inp,?_,ht,pt,⟨?_,?_,?_⟩⟩
  · intro p u e; exact Steps.pair ea eb (Steps.pair ed et e)
  · rw [xt,xd,xb,cp.target]
  · rw [xt,zd,xb,cp.z,zero_mask]; simp only [mask,fold_zero]
  · rw [xt,qd,xb,cp.uv,zero_mask]; simp only [mask,pair_zero]

end rind.x86_64.affine
