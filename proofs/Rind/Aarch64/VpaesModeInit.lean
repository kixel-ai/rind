module
public import Rind.Aarch64.VpaesModeLoop
@[expose] public section

/-! After saving the frame, x12 takes the public count and x2 the
schedule. These values must survive the preheat and all later calls. -/

open VG VG.AArch64 Rind.AArch64.Vpaes rind.aarch64.asm rind.vale

namespace rind.aarch64.vpaes

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

variable {j : Job} {s u : S}

structure Arguments (j : Job) : Prop where
  src : j.start.vg.gpr .x0 = j.data
  dst : j.start.vg.gpr .x1 = j.data
  len : j.start.vg.gpr .x2 = j.left 0
  key : j.start.vg.gpr .x3 = j.key
  iv : j.start.vg.gpr .x4 = j.iv
  table : j.start.vg.syms consts = j.table
  sp : j.start.vg.sp = j.sp
  read : InRegions (j.start.vg.rd ++ j.start.vg.wr) j.iv 16

def ivReg : Mode → VReg
  | .ctr => .v7
  | .dec => .v6
  | .enc => .v0

def loadIV (m : Mode) : List Ins :=
  copyCount ++ (if m = .ctr then [.vg (.ldr .w .x6 .x4 12)] else []) ++ [.ld1 1 .b16 (ivReg m) .x4 false]

def Layout.ivTrace (l : Layout) := (if l.mode = .ctr then [Leak.addr (l.iv + 12)] else []) ++ [.addr l.iv]

def preheatMode (m : Mode) : Prog I :=
  .call (baseName m.inverse ++ "_preheat") (.block (preheatCode m.inverse))

theorem load_iv (a : Arguments j) :
    ∃ s, execBlock I (loadIV j.mode) j.start = some (s,j.ivTrace) ∧
      s.vg.gpr .x12 = j.left 0 ∧ s.vg.gpr .x2 = j.key ∧ s.vg.v (ivReg j.mode) = j.iv0 ∧
      (j.mode = .ctr → s.vg.read .w .x6 = j.iv0.extractLsb' 96 32) ∧
      s.vg.mem = j.start.vg.mem ∧ Frame j.start s [ivReg j.mode] [.x2,.x6,.x12] := by
  have read := a.read
  have w := InRegions.sub read 12 4 (by decide)
  unfold Layout.ivTrace
  cases j.mode <;> (
    apply ex_of_eq
    · rw [execBlock_acc]
      a64_run [loadIV,ivReg,copyCount,a.len,a.key,a.iv, Rind.AArch64.ldVecs, Rind.AArch64.advance,
        VG.AArch64.addr,Size.bytes,Nat.reduceLeDiff,eq_self_iff_true,ite_true,read,w]
      rfl
    · simp
    · refine ⟨rfl,rfl,rfl,?_,rfl,by unfold ivReg; a64_out⟩
      first | (intro h; contradiction) | (intro; simp only [VG.AArch64.State.read,
        Size.bits, gpr_setV, gpr_write_w, ↓reduceIte, BitVec.setWidth_eq, narrow_word]; exact read_last_word _ _))

structure Heated (j : Job) (s : S) : Prop extends AtBlock j 0 s where
  data : s.vg.v (ivReg j.mode) = j.iv0
  word : j.mode = .ctr → s.vg.read .w .x6 = j.iv0.extractLsb' 96 32

theorem heat (a : Arguments j) (h : Valid j) :
    ∃ s u, execBlock I (loadIV j.mode) j.start = some (s,j.ivTrace) ∧
      Exec I (preheatMode j.mode) s (preheatTrace j.mode.inverse j.table) u ∧ Heated j u := by
  obtain ⟨s,e,x,key,iv,w,m,f⟩ := load_iv a
  have tab : s.vg.syms consts = j.table := (congrFun f.syms _).trans a.table
  have c : Constants s := by
    constructor
    · rw [tab,f.rd,f.wr]; exact h.table
    · intro i hi; rw [tab,m]; exact h.row _ hi
  obtain ⟨u,g,r,t,v⟩ := preheat_run j.mode.inverse (baseName j.mode.inverse ++ "_preheat") c
  rw [tab] at g
  have reg (i : Reg) (hi : i ∉ callRegs) (n : i ∉ [Reg.x2,.x6,.x12]) :
      u.vg.gpr i = j.start.vg.gpr i := (r.gpr _ hi).trans (f.gpr _ n)
  refine ⟨s,u,e,g,⟨⟨⟨?_,?_,r.sp.trans (f.sp.trans a.sp),r.fp.trans f.x29,r.rd.trans f.rd,
    r.wr.trans f.wr,(congrFun r.syms _).trans tab,(r.gpr .x2 (by decide)).trans key,
    (reg .x4 (by decide) (by decide)).trans a.iv,t⟩,r.mem.trans m,?_,(r.gpr .x12 (by decide)).trans x⟩,?_⟩,
    (v _ (by cases j.mode <;> decide)).trans iv,?_⟩
  · intro i hi ne
    exact reg _ (by cases i <;> first | decide | contradiction) (by cases i <;> first | decide | contradiction)
  · intro enc i hi
    exact (v _ (by cases i <;> first | decide | contradiction)).trans
      (f.v _ (by rw [enc]; cases i <;> first | decide | contradiction))
  · rw [reg .x1 (by decide) (by decide),a.dst, Layout.ptr,rowAddr]; simp
  · rw [reg .x0 (by decide) (by decide),a.src, Layout.ptr,rowAddr]; simp
  · intro e
    simp only [VG.AArch64.State.read,r.gpr .x6 (by decide)]
    exact w e

def oddBit (m : Mode) : Fin 64 := if m = .ctr then 0 else 4

theorem test_bit (l : Layout) (b : 16*l.n < 2^64) :
    decide (l.left 0 &&& ((1 : Addr) <<< (oddBit l.mode).val) = 0) = decide (l.n%2 = 0) := by
  have mask (i : Nat) : ((1 : Addr) <<< i) = BitVec.twoPow 64 i := by
    simp [BitVec.twoPow]
  rw [mask,BitVec.and_twoPow,← BitVec.testBit_toNat,Nat.testBit_eq_decide_div_mod_eq]
  have nz : BitVec.twoPow 64 (oddBit l.mode).val ≠ 0 := by cases l.mode <;> decide
  have div : (l.left 0).toNat / 2^(oddBit l.mode).val = l.n := by
    simp only [Layout.left,BitVec.toNat_ofNat,Nat.sub_zero, Mode.scale,oddBit]
    split
    · change (1*l.n % 2^64)/1 = l.n; omega
    · change (16*l.n % 2^64)/16 = l.n; omega
  rw [div]
  by_cases e : l.n%2 = 1
  · simpa [e] using nz
  · simp [show l.n%2 = 0 by omega]

def testOdd (m : Mode) : List Ins :=
  [.tstBit .x12 (oddBit m)] ++ (if m = .ctr then [.vg (.rev32 .x6 .x6)] else [])

theorem check_odd (p : Heated j s) (h : Valid j) (m : j.mode ≠ .enc) :
    ∃ u, execBlock I (testOdd j.mode) s = some (u,[]) ∧ Live j 0 false u ∧
      I.eval (.flags .eq) u = some (decide (j.n%2 = 0)) := by
  have run : ∃ u, execBlock I (testOdd j.mode) s = some (u,[]) ∧ Frame s u [] [.x6] ∧
      u.vg.mem = s.vg.mem ∧ (j.mode = .ctr → u.vg.read .w .x6 = rev32 (s.vg.read .w .x6)) ∧
      u.vg.zf = decide (s.vg.gpr .x12 &&& ((1 : Addr) <<< (oddBit j.mode).val) = 0) := by
    unfold testOdd
    split <;> (
      apply ex_of_eq
      · rw [execBlock_acc]; a64_run [Nat.reduceLeDiff]; rfl
      · rfl
      · refine ⟨?_,rfl,?_,rfl⟩
        · a64_out
        · intro e
          first | contradiction | simp only [VG.AArch64.State.read, gpr_write_w, ↓reduceIte, Size.bits, narrow_word])
  obtain ⟨u,e,f,mem,w,z⟩ := run
  have a : AtBlock j 0 u :=
    ⟨⟨p.toRegs.step f (by simp) (by decide), mem.trans p.mem,(f.gpr .x1 (by decide)).trans p.dst,
      (f.gpr .x12 (by decide)).trans p.left⟩,(f.gpr .x0 (by decide)).trans p.src⟩
  have data := (f.v _ (by simp)).trans p.data
  rw [p.left,test_bit _ h.bound] at z
  refine ⟨u,e,⟨a,?_⟩,congrArg some z⟩
  unfold Carry
  cases mode : j.mode <;> rw [mode] at data
  · exact ⟨by rw [counter_zero]; exact data,by simp,by rw [w mode,p.word mode]; exact count_word _⟩
  · contradiction
  · exact data

noncomputable def Layout.workTrace (l : Layout) :=
  l.ivTrace ++ (preheatTrace l.mode.inverse l.table ++
    if l.mode = .enc then l.loopTrace false 0 (l.n-1) else l.oddTrace)

def workCode (m : Mode) : Prog I :=
  .seq (.block (loadIV m)) (.seq (preheatMode m)
    (if m = .enc then iterations m false else .seq (.block (testOdd m)) (oddLoop m)))

theorem work_run (a : Arguments j) (h : Valid j) (pos : 0 < j.n) :
    ∃ u, Exec I (workCode j.mode) j.start j.workTrace u ∧ Finished j u := by
  obtain ⟨s,v,e,f,p⟩ := heat a h
  unfold Layout.workTrace workCode
  split
  · next enc =>
    have live : Live j 0 false v := ⟨p.toAtBlock, by simpa only [Carry,enc,ivReg,Job.chain] using p.data⟩
    obtain ⟨u,g,q⟩ := live.loop h (fun _ => rfl) (j.n-1) (by simp [batch]; omega)
    exact ⟨u,.seq (.block e) (.seq f g),q.done⟩
  · next ne =>
    obtain ⟨w,g,q,t⟩ := check_odd p h ne
    obtain ⟨u,z,r⟩ := odd_run q h ne pos t
    exact ⟨u,.seq (.block e) (.seq f (.seq (.block g) z)),r⟩

end rind.aarch64.vpaes

/-- info: 'rind.aarch64.vpaes.work_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.work_run
