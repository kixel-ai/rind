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

abbrev tmp (s : S) := sp s - 4
abbrev maskVec : vec := 0x06810681068106810681068106810681

/-- A leaf that spills each bit to the red zone. The destination is
16-byte aligned and the return slot lies outside it. -/
structure MessagePre (s : S) extends Buffers (src s) (dst s) 512 (red s) where
  ret : (retSlot s).Disjoint ⟨dst s,512⟩
  poly : (dst s).toNat % 16 = 0
  rd : s.vg.rd = [⟨src s,32⟩]
  wr : s.vg.wr = [red s, ⟨dst s,512⟩]

/-- Everything the program keeps, once the mask is loaded. -/
structure Kept (s u : S) : Prop where
  rsp : u.vg.gpr .rsp = sp s
  saved : ∀ r ∈ [Reg.rbx,.rbp,.r12,.r13,.r14,.r15], u.vg.gpr r = s.vg.gpr r
  rd : u.vg.rd = s.vg.rd
  wr : u.vg.wr = s.vg.wr
  r : u.vg.gpr .rsi = src s
  mask : u.vg.xmm .xmm0 = maskVec
  ret : Same (retSlot s) s.vg.mem u.vg.mem
  input : Same ⟨src s,32⟩ s.vg.mem u.vg.mem

structure Inv (s : S) (i : Nat) (u : S) : Prop extends Kept s u where
  d : u.vg.gpr .rdi = row (dst s) i
  index : u.vg.gpr .rax = off i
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

theorem redTmp (s : S) : (red s).Contains (tmp s) 4 := by
  unfold red tmp Region.Contains; dsimp; bv_omega

theorem tmpDisp (p : Addr) : p + BitVec.ofInt 64 (-4) = p - 4 := by bv_decide

theorem retTmp (s : S) : (retSlot s).Disjoint ⟨tmp s,4⟩ := by
  intro x; unfold retSlot tmp Region.Contains; dsimp; bv_omega

/-- Split immediately before MOVDQA so the store proof can use the
already verified vector without reducing the full SIMD expression. -/
theorem compute_run (s : S) (h : MessagePre s) (i : Nat) (hi : i < 32) (u : S) (v : Inv s i u) :
    ∃ z, Exec I (.block (x86Row.take 52)) u
      (.addr (src s + off i) :: List.replicate 16 (.addr (tmp s))) z ∧
      Inv s i z ∧ z.vg.xmm .xmm3 = packed (s.vg.mem (src s + off i)) := by
  have load : InRegions (u.vg.rd ++ u.vg.wr) (src s + off i) 1 := by
    rw [v.rd,h.rd]; exact access (n:=32) (by simp) hi
  have st : InRegions u.vg.wr (tmp s) 4 := ⟨_, by rw [v.wr, h.wr]; simp, redTmp s⟩
  have ld : InRegions (u.vg.rd ++ u.vg.wr) (tmp s) 4 :=
    ⟨_, by rw [v.wr, h.wr]; simp, redTmp s⟩
  have b := v.input (src s + off i) (contains hi)
  simp only [tmp, BitVec.ofNat_eq_ofNat] at st ld
  have narrow (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by bv_decide
  have lowByte (x : VG.Byte) : (x.setWidth 64).setWidth 32 = x.setWidth 32 := by bv_decide
  apply runBlock
  · simp only [x86Row, extract, List.cons_append, List.nil_append, Nat.reduceEqDiff, ↓reduceIte,
      List.take_succ_cons, List.take_zero]
    rw [execBlock_acc]
    x_run [tmp, slot, v.r, v.index, v.rsp, v.mask, tmpDisp, load, st, ld,
      b, readW4, readBack, overwrite, narrow, lowByte, Nat.reduceLeDiff, Nat.reduceEqDiff, or_true, true_or]
    rfl
  · have ds := h.ds.sub_right (r₂' := ⟨tmp s,4⟩) (fun _ hx => (redTmp s).byte (show _ < 4 from hx))
    refine ⟨⟨⟨v.rsp, ?_, v.rd, v.wr, v.r, v.mask, v.ret.write (retTmp s) (Region.contains_self _ _) _,
      v.input.write h.ss (redTmp s) _⟩, v.d, v.index, ?_⟩, ?_⟩
    · intro r hr; refine Eq.trans ?_ (v.saved r hr)
      simp at hr; rcases hr with (_|_|_|_|_|_) <;> subst r <;> rfl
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
    rw [w.wr, h.wr]; exact access (n:=512) (by simp) (by omega)
  have al : (row (dst s) i).toNat % 16 = 0 := by
    have := h.poly
    simp only [row, off, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have rows := contains (a := dst s) (by omega : 16*i+16 ≤ 512)
  apply runBlock
  · simp only [x86Row, extract, List.cons_append, List.nil_append, Nat.reduceEqDiff, ↓reduceIte,
      List.drop_succ_cons, List.drop_zero]
    rw [execBlock_acc]
    x_run [w.d, w.index, x, out, al]
    rfl
  · refine ⟨⟨⟨w.rsp, ?_, w.rd, w.wr, w.r, w.mask, w.ret.write h.ret rows _,
      w.input.write h.sd rows _⟩, ?_, ?_, ?_⟩, ?_⟩
    · intro r hr; refine Eq.trans ?_ (w.saved r hr)
      simp at hr; rcases hr with (_|_|_|_|_|_) <;> subst r <;> rfl
    · change row (dst s) i + 16 = row (dst s) (i+1)
      rw [row, row, Nat.mul_add, Nat.mul_one, BitVec.add_assoc, off, off, BitVec.ofNat_add]; rfl
    · exact (BitVec.ofNat_add (n:=64) i 1).symm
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

def fills (d : Addr) (xs : List (Fin 32)) : List Leak :=
  xs.map fun k => .addr (row d k.val)

/-- The fill's stores leave everything else alone. -/
theorem fill_run (s : S) (h : MessagePre s) (xs : List (Fin 32)) (u : S) (v : Kept s u)
    (d : u.vg.gpr .rdi = dst s) :
    ∃ z, execBlock I (xs.map fun k =>
        .movdqaStore { base := .rdi, disp := ((16 * k.val : Nat) : Int) } .xmm0) u =
      some (z, fills (dst s) xs) ∧ Kept s z ∧ z.vg.gpr = u.vg.gpr := by
  induction xs generalizing u with
  | nil => exact ⟨_, rfl, v, rfl⟩
  | cons k xs ih =>
    let a := row (dst s) k.val
    have p : Region.Contains ⟨dst s,512⟩ a 16 := contains (by omega)
    have w : InRegions u.vg.wr a 16 := ⟨_, by rw [v.wr,h.wr]; simp, p⟩
    have al : a.toNat % 16 = 0 := by
      have := h.poly
      simp only [a, row, off, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have ea : u.vg.ea { base := .rdi, disp := ((16 * k.val : Nat) : Int) } = a := by
      simp only [State.ea, d, a, row, off, BitVec.ofInt_natCast]
    let t : S := { u with vg := { u.vg with mem := u.vg.mem.writeW a (u.vg.xmm .xmm0) } }
    have vt : Kept s t :=
      { v with ret := v.ret.write h.ret p _, input := v.input.write h.sd p _ }
    obtain ⟨z, ez, vz, gz⟩ := ih t vt d
    refine ⟨z, ?_, vz, gz⟩
    have step : Rind.X86_64.exec (.movdqaStore { base := .rdi, disp := ((16 * k.val : Nat) : Int) } .xmm0) u =
        some t := by
      simp only [Rind.X86_64.exec, ea, al, ↓reduceIte, State.store128, w, Option.map_some]
      rfl
    simp only [List.map_cons, VG.execBlock]
    rw [step]
    simp only [ez, Option.map_some, fills, List.map_cons, Rind.X86_64.addrs, ea]
    rfl

theorem init_run (s : S) (h : MessagePre s) :
    ∃ z, Exec I (.block x86Init) s (.addr 0 :: fills (dst s) (List.finRange 32)) z ∧
      Inv s 0 z := by
  let u : S := { s with vg := s.vg.setXmm .xmm0 maskVec }
  have v : Kept s u := ⟨rfl, fun _ _ => rfl, rfl, rfl, rfl, by simp [u, xmm_setXmm],
    fun _ _ => rfl, fun _ _ => rfl⟩
  have first : execBlock I [.rip (.movdqa .xmm0) ".rodata.cst16" mask] s = some (u, [.addr 0]) := by
    rw [execBlock_acc]
    x_run [show Rind.X86_64.static128 mask = some maskVec by decide]
    rfl
  obtain ⟨t, ef, vt, gt⟩ := fill_run s h (List.finRange 32) u v rfl
  have last : ∃ z, execBlock I [.vg (.alu32 .xor .rax (.reg .rax)), .lea .rcx slot, .align 16] t =
      some (z, []) ∧ Inv s 0 z := by
    apply ex_of_eq (t := [])
    · rw [execBlock_acc]
      x_run [BitVec.setWidth_zero]
      rfl
    · rfl
    · refine ⟨⟨vt.rsp, ?_, vt.rd, vt.wr, vt.r, vt.mask, vt.ret, vt.input⟩, ?_, ?_, fun _ hj => by omega⟩
      · intro r hr; refine Eq.trans ?_ (vt.saved r hr)
        simp at hr; rcases hr with (_|_|_|_|_|_) <;> subst r <;> rfl
      · change t.vg.gpr .rdi = dst s + off 0
        rw [gt]; exact (BitVec.add_zero _).symm
      · rfl
  obtain ⟨z, el, vz⟩ := last
  refine ⟨z, .block ?_, vz⟩
  unfold x86Init x86Fill
  rw [VG.execBlock_append, VG.execBlock_append, first]
  simp only [Option.bind_some, ef, el, Option.map_some, List.append_nil]
  rfl

def messageTrace (p r d : Addr) :=
  .addr 0 :: fills d (List.finRange 32) ++ iterations (rowTrace r d (p-4)) 0 31

theorem message_run (s : S) (h : MessagePre s) :
    ∃ z, Exec I x86Message s (messageTrace (sp s) (src s) (dst s)) z ∧
      Preserved s z ∧ Correct (src s) (dst s) s.vg.mem z.vg.mem 32 := by
  obtain ⟨u,e,v⟩ := init_run s h
  obtain ⟨z,f,w⟩ := loop_run (M:=I) _ (Inv s) (row_run s h) v
  exact ⟨z, .seq e f, ⟨w.rsp, w.wr, w.saved, w.ret⟩, w.out⟩

theorem message_ct : ConstantTime I MessagePre
    (fun s u => sp s = sp u ∧ src s = src u ∧ dst s = dst u) x86Message := by
  intro s u _ _ _ _ hs hu hp e f
  rw [(e.det (message_run s hs).choose_spec.1).1, (f.det (message_run u hu).choose_spec.1).1,
    hp.1, hp.2.1, hp.2.2]

end Rind.Rust.X86
