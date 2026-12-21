module
public import Rind.X86_64.AffineSqr
public import Rind.X86_64.Sqrx8xMontTail
public import Rind.X86_64.Mul4xProof
@[expose] public section

/-! The 15 field elements on the stack of each mixed addition. CALL writes
a return address immediately below them. RET checks and releases that word.
The other eight scratch bytes and the six saved registers are above them. -/

namespace rind.x86_64.affine
open VG VG.X86_64 Rind.X86_64.Affine rind.x86_64.asm
open rind.x86_64.mul4x (wa lose_byte others_mxcsr)
open rind.x86_64.sqrx8xmont (call_ok ret_ok)

set_option maxHeartbeats 1000000

/-- Byte agreement away from a single written range. -/
def Keeps (m m' : Mem) (p : Addr) (n : Nat) := ∀ y, n ≤ (y - p).toNat → m' y = m y

theorem keeps_write (m : Mem) (p : Addr) {w : Nat} (x : BitVec w) :
    Keeps m (m.writeW p x) p (w / 8) := fun y h => write_other _ _ _ _ y h

theorem keeps_store (m : Mem) (p : Addr) (x : Words) : Keeps m (store m p x) p 32 := by
  intro y h
  unfold store wa
  repeat' rw [keeps_write _ _ _ y (by bv_omega)]

theorem same_read {m m' : Mem} (p : Addr) (w : Nat)
    (h : ∀ i < w / 8, m' (p + BitVec.ofNat 64 i) = m (p + BitVec.ofNat 64 i)) :
    m'.readW p w = m.readW p w := by
  unfold Mem.readW
  rw [read_congr m m' p _ h]

theorem same_load {m m' : Mem} (p : Addr)
    (h : ∀ i < 32, m' (p + BitVec.ofNat 64 i) = m (p + BitVec.ofNat 64 i)) :
    load m' p = load m p := by
  unfold load wa
  congr 1 <;> apply same_read <;> intro i hi
  · exact h i (by omega)
  all_goals
    simp only [BitVec.add_assoc, BitVec.reduceMul]
    apply h
    simp only [BitVec.toNat_ofNat]
    omega

theorem load_store (m : Mem) (p : Addr) (x : Words) : load (store m p x) p = x := by
  unfold load store wa
  simp (disch := (unfold Apart; constructor <;> bv_omega)) only [readW_writeW_self, readW_writeW_sep]

abbrev Slots := Nat → Words

def put (v : Slots) (i : Nat) (x : Words) : Slots := fun j => if j = i then x else v j

/-- The unchanged parts of a run between the input copies and selection. -/
structure Context where
  base : Addr
  rest : List Region
  snapshot : S
  space : snapshot.lo.toNat + 8 ≤ base.toNat
  bound : base.toNat + 544 ≤ 2^64

def Context.fp (c : Context) : Addr := c.base - 8
def Context.slot (c : Context) (i : Nat) : Addr := wa c.base (4*i)
def Context.poly (c : Context) := c.snapshot.vg.syms polyName

namespace Context

theorem offset (c : Context) (i : Nat) (hi : i < 15) :
    (c.slot i - c.fp).toNat = 8 + 32*i := by
  unfold slot fp wa
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat, show (8 : W).toNat = 8 from rfl]
  omega

theorem addr (c : Context) (i : Nat) (hi : i < 15) :
    (c.slot i).toNat = c.base.toNat + 32*i := by
  have := c.bound
  simp only [slot, wa, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

theorem fp_nat (c : Context) : c.fp.toNat + 8 = c.base.toNat := by
  have := c.space
  simp only [fp, BitVec.toNat_sub, show (8 : W).toNat = 8 from rfl]
  omega

theorem write_slots (c : Context) (i : Nat) (hi : i < 15) (m : Mem) (x : Words) :
    Keeps m (store m (c.slot i) x) c.fp 488 := by
  intro y hy
  apply keeps_store
  have := c.offset i hi
  bv_omega

theorem load_other (c : Context) (i j : Nat) (hi : i < 15) (hj : j < 15) (h : i ≠ j) (m : Mem) (x : Words) :
    load (store m (c.slot i) x) (c.slot j) = load m (c.slot j) := by
  apply same_load
  intro b hb
  apply keeps_store
  have := c.addr i hi
  have := c.addr j hj
  have := c.bound
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem ret_word (c : Context) (i : Nat) (hi : i < 15) (m : Mem) (x : Words) :
    (store m (c.slot i) x).readW c.fp 64 = m.readW c.fp 64 := by
  apply same_read
  intro b hb
  apply keeps_store
  have := c.addr i hi
  have := c.fp_nat
  have := c.bound
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

end Context

/-- The same logical slots while in the caller and while in a helper. -/
structure Active (c : Context) (v : Slots) (inner : Bool) (s : S) : Prop where
  sp : s.vg.gpr .rsp = if inner then c.fp else c.base
  wr : s.vg.wr = (if inner then ⟨c.fp,552⟩ else ⟨c.base,544⟩) :: c.rest
  rd : s.vg.rd = c.snapshot.vg.rd
  lo : s.lo = c.snapshot.lo
  mx : s.vg.mxcsr = c.snapshot.vg.mxcsr
  syms : s.vg.syms = c.snapshot.vg.syms
  mem : Keeps c.snapshot.vg.mem s.vg.mem c.fp 488
  slots : ∀ i < 15, load s.vg.mem (c.slot i) = v i

namespace Active
variable {c : Context} {v : Slots} {b : Bool} {s t : S} {gs : List Reg}

theorem same (h : Active c v b s) (f : Frame s t gs) (sp : Reg.rsp ∉ gs) (hm : t.vg.mem = s.vg.mem) :
    Active c v b t := by
  refine ⟨(f.gpr _ sp).trans h.sp, f.wr.trans h.wr, f.rd.trans h.rd, f.lo.trans h.lo,
    (others_mxcsr f.others).trans h.mx, (syms_frame f).trans h.syms, ?_, ?_⟩
  · rw [hm]; exact h.mem
  · rw [hm]; exact h.slots

theorem write (h : Active c v b s) (f : Frame s t gs) (sp : Reg.rsp ∉ gs)
    (i : Nat) (hi : i < 15) (x : Words) (hm : t.vg.mem = store s.vg.mem (c.slot i) x) :
    Active c (put v i x) b t := by
  refine ⟨(f.gpr _ sp).trans h.sp, f.wr.trans h.wr, f.rd.trans h.rd, f.lo.trans h.lo,
    (others_mxcsr f.others).trans h.mx, (syms_frame f).trans h.syms, ?_, ?_⟩
  · intro y hy
    rw [hm, c.write_slots i hi _ _ y hy, h.mem y hy]
  · intro j hj
    rw [hm, put]
    split
    · subst j; exact load_store _ _ _
    · rw [c.load_other i j hi hj (Ne.symm (by assumption)), h.slots j hj]

theorem spill (h : Active c v b s) {m : Mem} (hm : Keeps s.vg.mem m c.fp 8) :
    Keeps c.snapshot.vg.mem m c.fp 488 ∧ ∀ i < 15, load m (c.slot i) = v i := by
  refine ⟨fun y hy => (hm y (by omega)).trans (h.mem y hy), fun i hi => ?_⟩
  rw [← h.slots i hi]
  apply same_load
  intro j hj
  apply hm
  have := c.addr i hi
  have := c.fp_nat
  have := c.bound
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

private theorem move_syms {p : Addr} (e : Rind.X86_64.moveSp s p = some t) :
    t.vg.syms = s.vg.syms := by
  unfold Rind.X86_64.moveSp at e
  obtain ⟨n, _, he⟩ := Option.bind_eq_some_iff.mp e
  split_ifs at he <;> cases he <;> rfl

private theorem call_syms (e : Rind.X86_64.call s = some t) : t.vg.syms = s.vg.syms := by
  obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨g, hg, ht⟩ := Option.map_eq_some_iff.mp h
  cases ht
  simp only [VG.X86_64.State.store64] at hg
  split at hg <;> cases hg
  exact move_syms (t := u) hu

private theorem ret_syms {r : S} (e : Rind.X86_64.ret r s = some t) : t.vg.syms = s.vg.syms := by
  unfold Rind.X86_64.ret at e
  split at e
  · exact move_syms e
  · cases e

theorem enter (h : Active c v false s) :
    ∃ t, Rind.X86_64.call s = some t ∧ Active c v true t ∧
      (∀ r, r ≠ .rsp → t.vg.gpr r = s.vg.gpr r) ∧ t.vg.xmm = s.vg.xmm := by
  obtain ⟨u,e,sp,wr,mem,g,xmm,rd,mx,lo⟩ := call_ok s c.base 544 c.rest h.sp h.wr (by rw [h.lo]; exact c.space)
  have keep : Keeps s.vg.mem u.vg.mem c.fp 8 := by rw [mem]; exact keeps_write _ _ _
  have f := h.spill keep
  exact ⟨u,e,⟨sp,wr,rd.trans h.rd,lo.trans h.lo,mx.trans h.mx,(call_syms e).trans h.syms,f.1,f.2⟩,g,xmm⟩

/-- Compose the helper's execution with the matching call and return,
requiring that the body preserved the return word. -/
theorem leave {u : S} {is : List Ins} (label : String) (h : Active c v true u)
    (call : Rind.X86_64.call s = some t) (sp : t.vg.gpr .rsp = c.fp)
    (run : ∃ tr, execBlock I is t = some (u,tr))
    (ret : u.vg.mem.readW c.fp 64 = t.vg.mem.readW c.fp 64) :
    ∃ w, (∃ tr, Exec I (.call label (.block is)) s tr w) ∧ Active c v false w ∧
      (∀ r, r ≠ .rsp → w.vg.gpr r = u.vg.gpr r) ∧ w.vg.xmm = u.vg.xmm := by
  have lim := c.bound
  have hf := c.fp_nat
  obtain ⟨w,e,sp',wr,mem,g,xmm,rd,mx,lo⟩ :=
    ret_ok t u c.fp 552 c.rest sp h.sp ret h.wr (by decide) (by omega)
  have keep : Keeps u.vg.mem w.vg.mem c.fp 8 := by rw [mem]; exact fun y hy => lose_byte _ _ y _ _ hy
  have f := h.spill keep
  have p : c.fp + 8 = c.base := BitVec.sub_add_cancel _ _
  rw [p] at sp' wr
  obtain ⟨tr,run⟩ := run
  exact ⟨w,⟨_, Exec.call call (.block run) e⟩,
    ⟨sp',wr,rd.trans h.rd,lo.trans h.lo,mx.trans h.mx,(ret_syms e).trans h.syms,f.1,f.2⟩,g,xmm⟩

end Active
end rind.x86_64.affine
