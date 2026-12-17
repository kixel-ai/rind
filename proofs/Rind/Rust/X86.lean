module
public import Rind.Rust.Common
public import Rind.X86_64.Asm
@[expose] public section

namespace Rind.Rust.X86
open VG VG.X86_64
abbrev S := Rind.X86_64.State
abbrev I := Rind.X86_64.isa
abbrev sp (s : S) := s.vg.gpr .rsp
abbrev red (s : S) : Region := ⟨sp s - 128,128⟩
abbrev retSlot (s : S) : Region := ⟨sp s,8⟩
abbrev src (s : S) := s.vg.gpr .rsi
abbrev dst (s : S) := s.vg.gpr .rdi

def Preserved (s u : S) :=
  sp u = sp s ∧ u.vg.wr = s.vg.wr ∧
  (∀ r ∈ [Reg.rbx,.rbp,.r12,.r13,.r14,.r15], u.vg.gpr r = s.vg.gpr r) ∧
  Same (retSlot s) s.vg.mem u.vg.mem

structure CopyPre (s : S) extends Buffers (s.vg.gpr .rdx) (src s) 32 (red s) where
  ret : (retSlot s).Disjoint ⟨src s,32⟩
  rd : s.vg.rd = [⟨s.vg.gpr .rdx,32⟩]
  wr : s.vg.wr = [red s, ⟨src s,32⟩]

def copyTrace (sp r d : Addr) : List Leak :=
  [sp-8, sp-8, r, d, d+16, d, r+16, d+16].map Leak.addr

set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
set_option pp.maxSteps 800

theorem readW16 (m : VG.Mem) (a : Addr) : m.readW a 128 = m.read a 16 := rfl
theorem writeW16 (m : VG.Mem) (a : Addr) (v : vec) : m.writeW a v = m.write a 16 v := rfl
theorem writeW8 (m : VG.Mem) (a : Addr) (v : Addr) : m.writeW a v = m.write a 8 v := rfl
theorem low (m : VG.Mem) (a : Addr) (v : Addr) : m.write a 8 v a = v.setWidth 8 := by
  simp [VG.Mem.write]
  bv_decide

open rind.x86_64.asm hiding S I

section
variable (g : State) (r : XReg) (v : vec)
theorem gpr_setXmm : (g.setXmm r v).gpr = g.gpr := rfl
theorem xmm_setXmm (d : XReg) : (g.setXmm r v).xmm d = if d = r then v else g.xmm d := rfl
theorem rd_setXmm : (g.setXmm r v).rd = g.rd := rfl
theorem wr_setXmm : (g.setXmm r v).wr = g.wr := rfl
theorem mem_setXmm : (g.setXmm r v).mem = g.mem := rfl
end

theorem store4 (g : State) (a : Addr) (x : BitVec 32) :
    g.store32 a x = if InRegions g.wr a 4 then some (setMem g (g.mem.write a 4 x)) else none := rfl

syntax "x_run " "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| x_run [$xs,*]) => `(tactic|
    simp (config := { maxSteps := 300000 }) (disch := first | assumption | decide) only
      [$xs,*, execAcc_cons, execAcc_nil, Rind.X86_64.exec, Rind.X86_64.addrs,
       VG.X86_64.exec, VG.X86_64.addrs, srcAddrs, State.ea, State.setReg32,
       gpr_setXmm, xmm_setXmm, rd_setXmm, wr_setXmm, mem_setXmm,
       gpr_setReg, xmm_setReg, rd_setReg, wr_setReg, mem_setReg,
       gpr_arithFlags, xmm_arithFlags, rd_arithFlags, wr_arithFlags, mem_arithFlags,
       gpr_setFlags, xmm_setFlags, rd_setFlags, wr_setFlags, mem_setFlags, State.load8, State.load32, store4, gpr_setMem, xmm_setMem, rd_setMem, wr_setMem, mem_setMem,
       State.store64, State.load64, State.load128, State.store128, XOp.exec,
       execAlu, execAlu32, execShift32, readSrc, readSrc32, readW16, writeW16, writeW8,
       Option.map_some, Option.bind_some, BitVec.setWidth_eq,
       BitVec.ofInt_ofNat, BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.mul_one, BitVec.xor_self,
       Nat.reduceMul, Nat.reduceAdd, Nat.reduceLT,  and_true, true_and, reduceCtorEq,
       ↓reduceIte, List.map_nil, List.map_cons, List.cons_append, List.nil_append, List.append_nil])

theorem copy_run (s : S) (h : CopyPre s) :
    ∃ u, Exec I x86Copy s (copyTrace (sp s) (s.vg.gpr .rdx) (src s)) u ∧
      Preserved s u ∧ Copy (dst s) (s.vg.gpr .rdx) (src s) s.vg.mem u.vg.mem := by
  have spill : (red s).Contains (sp s-8) 8 := by unfold red Region.Contains; dsimp; bv_omega
  have w : InRegions s.vg.wr (sp s-8) 8 := ⟨_, by rw [h.wr]; simp, spill⟩
  have r : InRegions (s.vg.rd ++ s.vg.wr) (sp s-8) 1 :=
    ⟨red s, by rw [h.wr]; simp, spill.byte (by simp)⟩
  have w0 : InRegions s.vg.wr (src s) 16 := by rw [h.wr]; exact atBase (n:=32) (by simp) (by decide)
  have w1 : InRegions s.vg.wr (src s+16) 16 := by rw [h.wr]; exact access (n:=32) (i:=16) (by simp) (by decide)
  have d0 : InRegions (s.vg.rd ++ s.vg.wr) (src s) 16 := by
    rw [h.wr]; exact atBase (n:=32) (by simp) (by decide)
  have d1 : InRegions (s.vg.rd ++ s.vg.wr) (src s+16) 16 := by
    rw [h.wr]; exact access (n:=32) (i:=16) (by simp) (by decide)
  have s0 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rdx) 16 := by
    rw [h.rd]; exact atBase (n:=32) (by simp) (by decide)
  have s1 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rdx+16) 16 := by
    rw [h.rd]; exact access (n:=32) (i:=16) (by simp) (by decide)
  have disp (p : Addr) : p + BitVec.ofInt 64 (-8) = p - 8 := by bv_decide
  simp only [src, sp, BitVec.ofNat_eq_ofNat] at w r w0 w1 d0 d1 s1
  unfold x86Copy
  apply runBlock
  · rw [execBlock_acc]
    x_run [copyTrace, sp, src, ne_eq, not_false_eq_true, low, disp, w, r, w0, w1, d0, d1, s0, s1]
    rfl
  · refine ⟨⟨rfl, rfl, ?_, ?_⟩, ?_⟩
    · intro r hr; simp at hr; rcases hr with (_|_|_|_|_|_) <;> subst r <;> rfl
    · have dr : (retSlot s).Disjoint (red s) := by
        intro x; unfold retSlot red Region.Contains; dsimp; bv_omega
      have init : Same (retSlot s) s.vg.mem s.vg.mem := fun _ _ => rfl
      exact ((init.write dr spill _).write h.ret (a:=src s) (n:=16) (by simp [Region.Contains]) _).write h.ret
        (contains (by decide : 16+16 ≤ 32)) _
    · have sep (p : Addr) (hd : Region.Disjoint ⟨p,32⟩ (red s)) (k : Nat) (hk : k+16 ≤ 32) :
          (s.vg.mem.write (sp s-8) 8 (dst s)).read (p + off k) 16 = s.vg.mem.read (p + off k) 16 :=
        Mem.read_write_sep (hd.sep (contains hk) spill) (by decide)
      have dl := sep _ h.ds 0 (by decide)
      have sl := sep _ h.ss 0 (by decide)
      have dh := sep _ h.ds 16 (by decide)
      have sh := sep _ h.ss 16 (by decide)
      have last (m : VG.Mem) (v : vec) :
          (m.write (src s) 16 v).read (s.vg.gpr .rdx+16) 16 = m.read (s.vg.gpr .rdx+16) 16 :=
        Mem.read_write_sep (h.sd.sep (contains (by decide : 16+16 ≤ 32)) (by simp [Region.Contains])) (by decide)
      simp only [off, sp, src, dst, BitVec.ofNat_eq_ofNat, BitVec.add_zero] at dl sl dh sh last
      apply copy_out
      all_goals
        intro p hp hc
        subst p
        simp only [src, dst, last, dl, sl, dh, sh, XBinOp.eval]
        unfold dst at hc
        rcases hc with hc|hc <;> simp [hc, ofWords, ofBytes, byte, word, shufDwords, ofDwords, dword]

      all_goals bv_decide

theorem copy_ct : ConstantTime I CopyPre
    (fun s u => sp s = sp u ∧ s.vg.gpr .rdx = u.vg.gpr .rdx ∧ src s = src u)
    x86Copy := by
  intro s u _ _ _ _ hs hu hp e f
  rw [(e.det (copy_run s hs).choose_spec.1).1, (f.det (copy_run u hu).choose_spec.1).1,
    hp.1, hp.2.1, hp.2.2]

abbrev stack (s : S) : Region := ⟨sp s - 48,56⟩
abbrev saves (s : S) : Region := ⟨sp s - 24,32⟩
abbrev frame (s : S) := sp s - 40
abbrev tmp (s : S) := frame s + 12
def pushes (s : S) :=
  ((s.vg.mem.write (sp s-8) 8 (s.vg.gpr .r15)).write (sp s-16) 8 (s.vg.gpr .r14)).write
    (sp s-24) 8 (s.vg.gpr .rbx)

structure MessagePre (s : S) extends Buffers (src s) (dst s) 512 (stack s) where
  space : s.lo.toNat + 48 ≤ (sp s).toNat
  align : (sp s).toNat % 16 = 8
  poly : (dst s).toNat % 16 = 0
  rd : s.vg.rd = [⟨src s,32⟩]
  wr : s.vg.wr = [⟨sp s,0⟩,⟨dst s,512⟩]

structure Inv (s : S) (i : Nat) (u : S) : Prop where
  saved : Same (saves s) (pushes s) u.vg.mem
  bp : u.vg.gpr .rbp = s.vg.gpr .rbp
  r12 : u.vg.gpr .r12 = s.vg.gpr .r12
  r13 : u.vg.gpr .r13 = s.vg.gpr .r13
  rsp : u.vg.gpr .rsp = frame s
  rd : u.vg.rd = s.vg.rd
  wr : u.vg.wr = [⟨frame s,40⟩,⟨dst s,512⟩]
  r : u.vg.gpr .rbx = src s
  d : u.vg.gpr .r14 = row (dst s) i
  index : u.vg.gpr .r15 = off i
  mask : u.vg.xmm .xmm0 = 0x06810681068106810681068106810681
  input : Same ⟨src s,32⟩ s.vg.mem u.vg.mem
  out : Correct (src s) (dst s) s.vg.mem u.vg.mem i

theorem readW4 (m : VG.Mem) (a : Addr) : m.readW a 32 = m.read a 4 := rfl

theorem sat (x : BitVec 32) : satSignedWord (x.sshiftRight 16) = (x.sshiftRight 16).setWidth 16 := by
  unfold satSignedWord
  have l := x.le_toInt
  have u := x.toInt_lt
  simp only [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  split_ifs <;> first | rfl | omega

theorem pack (x y : vec) :
    XBinOp.packssdw.eval (XShiftOp.psrad.eval x 16#8) (XShiftOp.psrad.eval y 16#8) =
      ofWords (fun i => ((dword (if i < 4 then x else y) (i%4)).sshiftRight 16).setWidth 16) := by
  simp only [XBinOp.eval, XShiftOp.eval, ofWords, Nat.reduceLT, ↓reduceIte, Nat.reduceSub, Nat.reduceMod,
    show min (16#8).toNat 32 = 16 by decide,
    show ∀ a b c d, dword (ofDwords a b c d) 0 = a by intros; simp [ofDwords,dword]; bv_decide,
    show ∀ a b c d, dword (ofDwords a b c d) 1 = b by intros; simp [ofDwords,dword]; bv_decide,
    show ∀ a b c d, dword (ofDwords a b c d) 2 = c by intros; simp [ofDwords,dword]; bv_decide,
    show ∀ a b c d, dword (ofDwords a b c d) 3 = d by intros; simp [ofDwords,dword]; bv_decide,
    sat]

theorem saveSub (s : S) : ∀ x, (saves s).Contains x 1 → (stack s).Contains x 1 := by
  intro x; unfold saves stack Region.Contains; dsimp; bv_omega

/-- Split immediately before MOVDQA so the store proof can use the
already verified vector without reducing the full SIMD expression. -/
theorem compute_run (s : S) (h : MessagePre s) (i : Nat) (hi : i < 32) (u : S) (v : Inv s i u) :
    ∃ z, Exec I (.block (x86Row.take 52)) u
      (.addr (src s + off i) :: List.replicate 16 (.addr (tmp s))) z ∧
      Inv s i z ∧ z.vg.xmm .xmm3 = packed (s.vg.mem (src s + off i)) := by
  have load : InRegions (u.vg.rd ++ u.vg.wr) (src s + off i) 1 := by
    rw [v.rd,h.rd]; exact access (n:=32) (by simp) hi
  have st : InRegions u.vg.wr (frame s+12) 4 := by
    rw [v.wr]; exact access (n:=40) (i:=12) (by simp) (by decide)
  have ld : InRegions (u.vg.rd ++ u.vg.wr) (frame s+12) 4 := by
    rw [v.wr]; exact access (n:=40) (i:=12) (by simp) (by decide)
  have b := v.input (src s + off i) (contains hi)
  simp only [BitVec.ofNat_eq_ofNat] at st ld
  have narrow (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by bv_decide
  have lowByte (x : VG.Byte) : (x.setWidth 64).setWidth 32 = x.setWidth 32 := by bv_decide
  apply runBlock
  · simp only [x86Row, extract, List.cons_append, List.nil_append, Nat.reduceEqDiff, ↓reduceIte,
      List.take_succ_cons, List.take_zero]
    rw [execBlock_acc]
    x_run [tmp, slot, v.r, v.index, v.rsp, v.mask, load, st, ld,
      b, readW4, readBack, overwrite, narrow, lowByte, Nat.reduceLeDiff, Nat.reduceEqDiff, or_true, true_or]
    rfl
  · have ts : (stack s).Contains (tmp s) 4 := by unfold stack tmp frame Region.Contains; dsimp; bv_omega
    have ds := h.ds.sub_right (r₂' := ⟨tmp s,4⟩) (fun _ hx => ts.byte (show _ < 4 from hx))
    have sep : (saves s).Disjoint ⟨tmp s,4⟩ := by
      intro x; unfold saves tmp frame Region.Contains; dsimp; bv_omega
    refine ⟨⟨v.saved.write sep (Region.contains_self _ _) _,v.bp,v.r12,v.r13,v.rsp,v.rd,v.wr,v.r,v.d,
      v.index,v.mask,v.input.write h.ss ts _,?_⟩,?_⟩
    · intro j hj
      change (u.vg.mem.write (tmp s) 4 _).read (dst s + off (16*j)) 16 = _
      rw [VG.Mem.read_write_sep (ds.sep (contains (by omega : 16*j+16 ≤ 512))
        (Region.contains_self _ _)) (by decide)]
      exact v.out j hj
    · simp only [xmm_setXmm, ↓reduceIte]
      rw [show ∀ x y, XBinOp.pand.eval x y = x &&& y by intros; rfl, pack]
      simp only [XBinOp.eval, dword, qword, ofDwords, ofWords, packed, VG.AArch64.ofVHalves,
        Nat.reduceMul, Nat.reduceMod, Nat.reduceLT, ↓reduceIte]
      bv_decide

theorem row_run (s : S) (h : MessagePre s) (i : Nat) (hi : i < 32) (u : S) (v : Inv s i u) :
    ∃ z, Exec I (.block x86Row) u (rowTrace (src s) (dst s) (tmp s) i) z ∧
      Inv s (i+1) z ∧ I.eval (.vg .ne) z = some (decide (i+1 ≠ 32)) := by
  obtain ⟨t,e,w,x⟩ := compute_run s h i hi u v
  suffices ∃ z, Exec I (.block (x86Row.drop 52)) t [.addr (row (dst s) i)] z ∧
      Inv s (i+1) z ∧ I.eval (.vg .ne) z = some (decide (i+1 ≠ 32)) by
    obtain ⟨z,f,post⟩ := this
    cases e with
    | block e => cases f with
      | block f =>
        refine ⟨z,.block ?_,post⟩
        rw [← List.take_append_drop 52 x86Row, VG.execBlock_append, e]
        simp only [Option.bind_some, f, Option.map_some]
        rfl
  have out : InRegions t.vg.wr (row (dst s) i) 16 := by
    rw [w.wr]; exact access (n:=512) (by simp) (by omega)
  have al : (row (dst s) i).toNat % 16 = 0 := by
    have := h.poly
    simp only [row, off, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  apply runBlock
  · simp only [x86Row, extract, List.cons_append, List.nil_append, Nat.reduceEqDiff, ↓reduceIte,
      List.drop_succ_cons, List.drop_zero]
    rw [execBlock_acc]
    x_run [w.d, w.index, x, out, al]
    rfl
  · refine ⟨⟨?_,w.bp,w.r12,w.r13,w.rsp,w.rd,w.wr,w.r,?_,?_,w.mask,?_,?_⟩,?_⟩
    · exact w.saved.write (h.ds.sub_right (saveSub s)).symm (contains (by omega : 16*i+16 ≤ 512)) _
    · change row (dst s) i + 16 = row (dst s) (i+1)
      rw [row, row, Nat.mul_add, Nat.mul_one, BitVec.add_assoc, off, off, BitVec.ofNat_add]; rfl
    · exact (BitVec.ofNat_add (n:=64) i 1).symm
    · exact w.input.write h.sd (contains (by omega : 16*i+16 ≤ 512)) _
    · intro j hj
      change (t.vg.mem.write (row (dst s) i) 16 (packed _)).read (row (dst s) j) 16 = _
      by_cases eq : j = i
      · subst j; exact readBack _ _ _ _ (by decide)
      · rw [VG.Mem.read_write_sep (earlier _ (by omega : j < i) hi) (by decide)]
        exact w.out j (by omega)
    · change some (!(off i + 1 - 32 == 0)) = _
      have e : off i + 1 = off (i+1) := (BitVec.ofNat_add (n:=64) i 1).symm
      have z : off (i+1) = 32 ↔ i+1 = 32 := by rw [BitVec.toNat_eq]; simp [off]; omega
      simp only [e, show ∀ a : Addr, (a == 0) = decide (a = 0) by intro a; exact Bool.eq_iff_iff.mpr (by simp), show off (i+1) - 32 = 0 ↔ off (i+1) = 32 by bv_omega,
        z, ne_eq, decide_not]

def entryTrace (p d got : Addr) : List Leak :=
  [p-8,p-16,p-24,got,p-48,d,0].map Leak.addr

structure Call (s u : S) : Prop where
  mem : u.vg.mem = pushes s
  bp : u.vg.gpr .rbp = s.vg.gpr .rbp
  r12 : u.vg.gpr .r12 = s.vg.gpr .r12
  r13 : u.vg.gpr .r13 = s.vg.gpr .r13
  rsp : u.vg.gpr .rsp = frame s
  rd : u.vg.rd = s.vg.rd
  wr : u.vg.wr = [⟨frame s,40⟩,⟨dst s,512⟩]
  r : u.vg.gpr .rbx = src s
  d : u.vg.gpr .r14 = dst s
  index : u.vg.gpr .r15 = 0
  arg : u.vg.gpr .rdi = dst s
  val : u.vg.gpr .rsi = 0
  len : u.vg.gpr .rdx = 512
  lo : u.lo = s.lo
  got : u.vg.syms "memset@GOT" = s.vg.syms "memset@GOT"

theorem setup (s : S) (h : MessagePre s) :
    ∃ z, Exec I (.block (x86Init.take 9)) s [.addr (sp s-8),.addr (sp s-16),.addr (sp s-24)] z ∧
      Call s z := by
  have space := h.space
  unfold sp at space
  let p := s.vg.gpr .rsp
  have w := h.wr
  unfold sp dst at w
  have sub8 : p - 8 - 8 = p - 16 := by bv_omega_using []
  have sub16 : p - 16 - 8 = p - 24 := by bv_omega_using []
  have sub24 : p - 24 - 16 = p - 40 := by bv_omega_using []
  have down8 : s.lo.toNat ≤ (p-8).toNat ∧ (p-8).toNat ≤ p.toNat := by unfold p; bv_omega_using [space]
  have down16 : s.lo.toNat ≤ (p-16).toNat ∧ (p-16).toNat ≤ (p-8).toNat := by unfold p; bv_omega_using [space]
  have down24 : s.lo.toNat ≤ (p-24).toNat ∧ (p-24).toNat ≤ (p-16).toNat := by unfold p; bv_omega_using [space]
  have down40 : s.lo.toNat ≤ (p-40).toNat ∧ (p-40).toNat ≤ (p-24).toNat := by unfold p; bv_omega_using [space]
  have d8 : p.toNat - (p-8).toNat = 8 := by unfold p; bv_omega_using [space]
  have d16 : (p-8).toNat - (p-16).toNat = 8 := by unfold p; bv_omega_using [space]
  have d24 : (p-16).toNat - (p-24).toNat = 8 := by unfold p; bv_omega_using [space]
  have d40 : (p-24).toNat - (p-40).toNat = 16 := by unfold p; bv_omega_using [space]
  have push (a : Addr) (n : Nat) (hn : 8 ≤ n) :
      InRegions [⟨a,n⟩,⟨s.vg.gpr .rdi,512⟩] a 8 := atBase (n:=n) (by simp) hn
  simp only [p, BitVec.ofNat_eq_ofNat] at sub8 sub16 sub24 down8 down16 down24 down40 d8 d16 d24 d40
  apply runBlock
  · simp only [x86Init,List.take_succ_cons,List.take_zero]
    rw [execBlock_acc]
    x_run [sp, Rind.X86_64.moveSp, Rind.X86_64.claimed, w, List.tail_cons,
      sub8, sub16, sub24, down8, down16, down24, down40, d8, d16, d24, d40,
      push, or_true, true_or, or_false, false_or, show (16#32).signExtend 64 = 16#64 by decide]
    rfl
  · constructor <;> rfl

theorem init_run (s : S) (h : MessagePre s) :
    ∃ z, Exec I (.block x86Init) s (entryTrace (sp s) (dst s) (s.vg.syms "memset@GOT")) z ∧
      Inv s 0 z := by
  obtain ⟨u, e, c⟩ := setup s h
  have space := h.space
  have align := h.align
  have room : s.lo.toNat + 8 ≤ (frame s).toNat := by unfold frame; bv_omega_using [space]
  have al : (frame s).toNat % 16 = 0 := by unfold frame; bv_omega_using [space, align]
  have clear : InRegions [⟨frame s,40⟩,⟨dst s,512⟩] (dst s) 512 :=
    atBase (n:=512) (by simp) (by decide)
  have sub40 : frame s - 8 = sp s - 48 := by unfold frame; bv_omega_using []
  have len := c.len
  simp only [BitVec.ofNat_eq_ofNat] at sub40 len
  suffices ∃ z, Exec I (.block (x86Init.drop 9)) u
      [.addr (s.vg.syms "memset@GOT"), .addr (sp s-48), .addr (dst s), .addr 0] z ∧ Inv s 0 z by
    obtain ⟨z,f,v⟩ := this
    cases e with
    | block e => cases f with
      | block f =>
        refine ⟨z, .block ?_, v⟩
        rw [← List.take_append_drop 9 x86Init, VG.execBlock_append, e]
        simp [f, entryTrace]
  apply runBlock
  · simp only [x86Init, List.drop_succ_cons, List.drop_zero]
    rw [execBlock_acc]
    x_run [Rind.X86_64.memset512, Rind.X86_64.claimed, c.rsp, c.wr, c.mem, c.got, c.arg,
      c.val, len, c.lo, c.r, c.d, c.bp, c.r12, c.r13, c.index, c.rd, clear, room, al, sub40,
      ne_eq, not_false_eq_true, show Rind.X86_64.static128 mask = some 0x06810681068106810681068106810681 by decide]
    rfl
  · refine ⟨?_,c.bp,c.r12,c.r13,c.rsp,rfl,rfl,c.r,?_,c.index,rfl,?_,fun _ hj => by omega⟩
    · intro a ha
      have hd : ¬ (a - dst s).toNat < 512 := fun e => h.ds a e (saveSub s _ ha)
      change (if (a - dst s).toNat < 512 then 0 else (pushes s).write (sp s-48) 8 (u.vg.unknowns 16) a) = _
      rw [ite_eq_right hd, VG.Mem.write_apply]
      unfold saves Region.Contains at ha
      dsimp at ha
      bv_omega_using [ha]
    · exact c.d.trans (BitVec.add_zero _).symm
    · intro a ha
      have hd : ¬ (a - dst s).toNat < 512 := fun e => h.sd a ha e
      change (if (a - dst s).toNat < 512 then 0 else (pushes s).write (sp s-48) 8 (u.vg.unknowns 16) a) = _
      have hs := h.ss a ha
      unfold stack Region.Contains at hs
      dsimp at hs
      rw [ite_eq_right hd, pushes]
      repeat' rw [VG.Mem.write_apply (by bv_omega_using [hs])]

theorem keep {r : Region} {a : Addr} {n : Nat} {m : VG.Mem} (u : Nat → Addr)
    (h : r.Disjoint ⟨a,n⟩) : Same r m (lose m a n u) := by
  intro x hx
  exact ite_eq_right (show ¬ (x-a).toNat < n from h x hx)

theorem popRead (m : VG.Mem) (u : Nat → Addr) (p a : Addr) (n : Nat)
    (sep : VG.Mem.Sep p 8 a n) : (lose m a n u).readW p 64 = m.readW p 64 :=
  (keep (r:=⟨p,8⟩) u (fun x hx hy => sep x hx hy)).read (Region.contains_self _ _) (by decide)

theorem exit_run (s : S) (h : MessagePre s) (u : S) (v : Inv s 32 u) :
    ∃ z, Exec I (.block x86Exit) u [.addr (sp s-24), .addr (sp s-16), .addr (sp s-8)] z ∧
      Preserved s z ∧ Correct (src s) (dst s) s.vg.mem z.vg.mem 32 := by
  have space := h.space
  have rsp := v.rsp
  have w := v.wr
  unfold frame at rsp w
  have a40 : sp s - 40 + 16 = sp s - 24 := by bv_omega_using []
  have a24 : sp s - 24 + 8 = sp s - 16 := by bv_omega_using []
  have a16 : sp s - 16 + 8 = sp s - 8 := by bv_omega_using []
  have i40 : (sp s-40).toNat < (sp s-24).toNat := by bv_omega_using [space]
  have i24 : (sp s-24).toNat < (sp s-16).toNat := by bv_omega_using [space]
  have i16 : (sp s-16).toNat < (sp s-8).toNat := by bv_omega_using [space]
  have i8 : (sp s-8).toNat < (sp s).toNat := by bv_omega_using [space]
  have d40 : (sp s-24).toNat - (sp s-40).toNat = 16 := by bv_omega_using [space]
  have d24 : (sp s-16).toNat - (sp s-24).toNat = 8 := by bv_omega_using [space]
  have d16 : (sp s-8).toNat - (sp s-16).toNat = 8 := by bv_omega_using [space]
  have d8 : (sp s).toNat - (sp s-8).toNat = 8 := by bv_omega_using [space]
  have pop (a : Addr) (n : Nat) (hn : 8 ≤ n) :
      InRegions (u.vg.rd ++ [⟨a,n⟩,⟨dst s,512⟩]) a 8 := atBase (n:=n) (by simp) hn
  simp only [BitVec.ofNat_eq_ofNat] at rsp w a40 a24 a16 i40 i24 i16 i8 d40 d24 d16 d8
  apply runBlock
  · unfold x86Exit
    rw [execBlock_acc]
    x_run [Rind.X86_64.moveSp, Rind.X86_64.claimed, w, rsp, List.tail_cons, pop, BitVec.sub_add_cancel,
      a40, a24, a16, i40, i24, i16, i8, Nat.not_le.mpr i40, Nat.not_le.mpr i24, Nat.not_le.mpr i16,
      Nat.not_le.mpr i8, d40, d24, d16, d8, Nat.reduceLeDiff, Nat.reduceSub, and_false, false_and,
      or_true, true_or, or_false, false_or, show (16#32).signExtend 64 = 16#64 by decide]
    rfl
  · have saved (a : Addr) (ha : (saves s).Contains a 8) :
        u.vg.mem.readW a 64 = (pushes s).read a 8 := v.saved.read ha (by decide)
    have unchanged (r : Region) (sep : r.Disjoint ⟨sp s-40,40⟩) (m : VG.Mem)
        (f g k l : Nat → Addr) :
        Same r m (lose (lose (lose (lose m (sp s-40) 16 f) (sp s-24) 8 g) (sp s-16) 8 k) (sp s-8) 8 l) := by
      intro x hx
      have e := sep x hx
      unfold Region.Contains at e
      dsimp at e
      unfold lose
      simp only [ite_eq_right (show ¬ (x-(sp s-8)).toNat < 8 by bv_omega_using [e]),
        ite_eq_right (show ¬ (x-(sp s-16)).toNat < 8 by bv_omega_using [e]),
        ite_eq_right (show ¬ (x-(sp s-24)).toNat < 8 by bv_omega_using [e]),
        ite_eq_right (show ¬ (x-(sp s-40)).toNat < 16 by bv_omega_using [e])]
    refine ⟨⟨rfl, h.wr.symm, ?_, ?_⟩, ?_⟩
    · intro r hr
      simp at hr
      rcases hr with (_|_|_|_|_|_) <;> subst r
      all_goals try first | exact v.bp | exact v.r12 | exact v.r13
      all_goals
        simp (disch := (unfold VG.Mem.Sep; intro x; bv_omega_using [])) only
          [gpr_setReg, reduceCtorEq, ↓reduceIte, popRead]
        rw [saved _ (by unfold saves Region.Contains; dsimp; bv_omega_using []), pushes]
        simp only [BitVec.ofNat_eq_ofNat]
      · exact readBack _ _ 8 _ (by decide)
      · have sep : VG.Mem.Sep (sp s-16#64) 8 (sp s-24#64) 8 := by intro x; bv_omega_using []
        rw [VG.Mem.read_write_sep sep (by decide)]
        exact readBack _ _ 8 _ (by decide)
      · have sep : VG.Mem.Sep (sp s-8#64) 8 (sp s-24#64) 8 := by intro x; bv_omega_using []
        have sep' : VG.Mem.Sep (sp s-8#64) 8 (sp s-16#64) 8 := by intro x; bv_omega_using []
        rw [VG.Mem.read_write_sep sep (by decide), VG.Mem.read_write_sep sep' (by decide)]
        exact readBack _ _ 8 _ (by decide)
    · intro a ha
      have sep : (retSlot s).Disjoint ⟨sp s-40,40⟩ := by
        intro x; unfold retSlot Region.Contains; dsimp; bv_omega_using []
      refine (unchanged _ sep _ _ _ _ _ a ha).trans ((v.saved a ?_).trans ?_)
      · unfold retSlot saves Region.Contains at *; dsimp at ha ⊢; bv_omega_using [ha]
      · unfold retSlot Region.Contains at ha
        dsimp at ha
        unfold pushes
        repeat' rw [VG.Mem.write_apply (by bv_omega_using [ha])]
    · have sep := h.ds.sub_right (r₂':=⟨sp s-40,40⟩) (by
        intro x; unfold stack Region.Contains; dsimp; bv_omega_using [])
      intro j hj
      exact ((unchanged _ sep _ _ _ _ _).read (contains (by omega_using [hj] : 16*j+16 ≤ 512))
        (by decide)).trans (v.out j hj)

def messageTrace (p r d got : Addr) :=
  entryTrace p d got ++ (iterations (rowTrace r d (p-40+12)) 0 31 ++
    [.addr (p-24), .addr (p-16), .addr (p-8)])

theorem message_run (s : S) (h : MessagePre s) :
    ∃ z, Exec I x86Message s (messageTrace (sp s) (src s) (dst s) (s.vg.syms "memset@GOT")) z ∧
      Preserved s z ∧ Correct (src s) (dst s) s.vg.mem z.vg.mem 32 := by
  obtain ⟨u,e,v⟩ := init_run s h
  obtain ⟨t,f,w⟩ := loop_run (M:=I) _ (Inv s) (row_run s h) v
  obtain ⟨z,g,p⟩ := exit_run s h t w
  exact ⟨z,.seq e (.seq f g),p⟩

theorem message_ct : ConstantTime I MessagePre
    (fun s u => sp s = sp u ∧ src s = src u ∧ dst s = dst u ∧
      s.vg.syms "memset@GOT" = u.vg.syms "memset@GOT") x86Message := by
  intro s u _ _ _ _ hs hu hp e f
  rw [(e.det (message_run s hs).choose_spec.1).1, (f.det (message_run u hu).choose_spec.1).1,
    hp.1, hp.2.1, hp.2.2.1, hp.2.2.2]

end Rind.Rust.X86
