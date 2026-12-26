module
public import Rind.Rust.Common
public import Rind.X86_64.Asm
@[expose] public section

namespace Rind.Rust.X86
open VG VG.X86_64
abbrev S := Rind.X86_64.State
abbrev I := Rind.X86_64.isa
abbrev sp (s : S) := s.vg.gpr .rsp
abbrev retSlot (s : S) : Region := ⟨sp s,8⟩
abbrev src (s : S) := s.vg.gpr .rsi
abbrev dst (s : S) := s.vg.gpr .rdi

def Preserved (s u : S) :=
  sp u = sp s ∧ u.vg.wr = s.vg.wr ∧
  (∀ r ∈ [Reg.rbx,.rbp,.r12,.r13,.r14,.r15], u.vg.gpr r = s.vg.gpr r) ∧
  Same (retSlot s) s.vg.mem u.vg.mem

structure CopyPre (s : S) : Prop where
  sd : Region.Disjoint ⟨s.vg.gpr .rdx,32⟩ ⟨src s,32⟩
  ret : (retSlot s).Disjoint ⟨src s,32⟩
  rd : s.vg.rd = [⟨s.vg.gpr .rdx,32⟩]
  wr : s.vg.wr = [⟨src s,32⟩]

def copyTrace (r d : Addr) : List Leak := [r, d, d+16, d, r+16, d+16].map Leak.addr

set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
set_option pp.maxSteps 800

theorem readW16 (m : VG.Mem) (a : Addr) : m.readW a 128 = m.read a 16 := rfl
theorem writeW16 (m : VG.Mem) (a : Addr) (v : vec) : m.writeW a v = m.write a 16 v := rfl
theorem writeW8 (m : VG.Mem) (a : Addr) (v : Addr) : m.writeW a v = m.write a 8 v := rfl

open rind.x86_64.asm hiding S I

section
variable (g : State) (r : XReg) (v : vec)
theorem gpr_setXmm : (g.setXmm r v).gpr = g.gpr := rfl
theorem xmm_setXmm (d : XReg) : (g.setXmm r v).xmm d = if d = r then v else g.xmm d := rfl
theorem rd_setXmm : (g.setXmm r v).rd = g.rd := rfl
theorem wr_setXmm : (g.setXmm r v).wr = g.wr := rfl
theorem mem_setXmm : (g.setXmm r v).mem = g.mem := rfl
end

syntax "x_run " "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| x_run [$xs,*]) => `(tactic|
    simp (config := { maxSteps := 300000 }) (disch := first | assumption | decide) only
      [$xs,*, execAcc_cons, execAcc_nil, Rind.X86_64.exec, Rind.X86_64.addrs,
       VG.X86_64.exec, VG.X86_64.addrs, srcAddrs, State.ea, State.setReg32,
       gpr_setXmm, xmm_setXmm, rd_setXmm, wr_setXmm, mem_setXmm,
       gpr_setReg, xmm_setReg, rd_setReg, wr_setReg, mem_setReg,
       gpr_arithFlags, xmm_arithFlags, rd_arithFlags, wr_arithFlags, mem_arithFlags,
       gpr_setFlags, xmm_setFlags, rd_setFlags, wr_setFlags, mem_setFlags, State.load8, gpr_setMem, xmm_setMem, rd_setMem, wr_setMem, mem_setMem,
       State.store64, State.load64, State.load128, State.store128, XOp.exec,
       execAlu, execAlu32, execShift32, readSrc, readSrc32, readW16, writeW16, writeW8,
       Option.map_some, Option.bind_some, BitVec.setWidth_eq,
       BitVec.ofInt_ofNat, BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.mul_one, BitVec.xor_self,
       Nat.reduceMul, Nat.reduceAdd, Nat.reduceLT,  and_true, true_and, reduceCtorEq,
       ↓reduceIte, List.map_nil, List.map_cons, List.cons_append, List.nil_append, List.append_nil])

theorem copy_run (s : S) (h : CopyPre s) :
    ∃ u, Exec I x86Copy s (copyTrace (s.vg.gpr .rdx) (src s)) u ∧
      Preserved s u ∧ Copy (dst s) (s.vg.gpr .rdx) (src s) s.vg.mem u.vg.mem := by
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
  simp only [src, BitVec.ofNat_eq_ofNat] at w0 w1 d0 d1 s1
  unfold x86Copy
  apply runBlock
  · rw [execBlock_acc]
    x_run [copyTrace, src, w0, w1, d0, d1, s0, s1]
    rfl
  · refine ⟨⟨rfl, rfl, ?_, ?_⟩, ?_⟩
    · intro r hr; simp at hr; rcases hr with (_|_|_|_|_|_) <;> subst r <;> rfl
    · have init : Same (retSlot s) s.vg.mem s.vg.mem := fun _ _ => rfl
      exact (init.write h.ret (a:=src s) (n:=16) (by simp [Region.Contains]) _).write h.ret
        (contains (by decide : 16+16 ≤ 32)) _
    · have last (m : VG.Mem) (v : vec) :
          (m.write (src s) 16 v).read (s.vg.gpr .rdx+16) 16 = m.read (s.vg.gpr .rdx+16) 16 :=
        Mem.read_write_sep (h.sd.sep (contains (by decide : 16+16 ≤ 32)) (by simp [Region.Contains])) (by decide)
      simp only [src, BitVec.ofNat_eq_ofNat] at last
      apply copy_out
      all_goals
        intro p hp hc
        subst p
        simp only [src, dst, last, XBinOp.eval]
        unfold dst at hc
        rcases hc with hc|hc <;> simp [hc, ofWords, ofBytes, byte, word, shufDwords, ofDwords, dword]
      all_goals bv_decide

theorem copy_ct : ConstantTime I CopyPre
    (fun s u => s.vg.gpr .rdx = u.vg.gpr .rdx ∧ src s = src u) x86Copy := by
  intro s u _ _ _ _ hs hu hp e f
  rw [(e.det (copy_run s hs).choose_spec.1).1, (f.det (copy_run u hu).choose_spec.1).1,
    hp.1, hp.2]

abbrev maskVec : vec := 0x06810681068106810681068106810681
/-- The two registers the function pushes. -/
abbrev saves (s : S) : Region := ⟨sp s - 16,16⟩
/-- Its stack with the return address above them. -/
abbrev frame (s : S) : Region := ⟨sp s - 16,24⟩

/-- A leaf that pushes `rbp` and `rbx`. The destination is 16-byte aligned. -/
structure MessagePre (s : S) : Prop where
  sd : Region.Disjoint ⟨src s,32⟩ ⟨dst s,512⟩
  ss : Region.Disjoint ⟨src s,32⟩ (saves s)
  ds : (frame s).Disjoint ⟨dst s,512⟩
  poly : (dst s).toNat % 16 = 0
  lo : s.lo.toNat + 16 ≤ (sp s).toNat
  rd : s.vg.rd = [⟨src s,32⟩]
  wr : s.vg.wr = [retSlot s, ⟨dst s,512⟩]

/-- Memory after the pushes. -/
def stacked (s : S) : VG.Mem :=
  (s.vg.mem.write (sp s-8) 8 (s.vg.gpr .rbp)).write (sp s-16) 8 (s.vg.gpr .rbx)

/-- Everything the program keeps, once the mask is loaded. -/
structure Kept (s u : S) : Prop where
  rsp : u.vg.gpr .rsp = sp s - 16
  saved : ∀ r ∈ [Reg.r12,.r13,.r14,.r15], u.vg.gpr r = s.vg.gpr r
  rd : u.vg.rd = s.vg.rd
  wr : u.vg.wr = [frame s, ⟨dst s,512⟩]
  r : u.vg.gpr .rsi = src s
  mask : u.vg.xmm .xmm0 = maskVec
  stack : Same (frame s) (stacked s) u.vg.mem
  input : Same ⟨src s,32⟩ s.vg.mem u.vg.mem

structure Inv (s : S) (i : Nat) (u : S) : Prop extends Kept s u where
  d : u.vg.gpr .rdi = row (dst s) i
  index : u.vg.gpr .rax = off i
  out : Correct (src s) (dst s) s.vg.mem u.vg.mem i

/-- A bit's mask, as the scalar registers hold it. -/
def bitMask (b : VG.Byte) (k : Nat) : Addr := if b.getLsbD k then 0xffff else 0

structure Masks (b : VG.Byte) (u : S) : Prop where
  m0 : u.vg.gpr .rcx = bitMask b 0
  m1 : u.vg.gpr .rdx = bitMask b 1
  m2 : u.vg.gpr .r9 = bitMask b 2
  m3 : u.vg.gpr .r10 = bitMask b 3
  m4 : u.vg.gpr .r11 = bitMask b 4
  m5 : u.vg.gpr .rbx = bitMask b 5
  m6 : u.vg.gpr .rbp = bitMask b 6
  m7 : u.vg.gpr .r8 = bitMask b 7

theorem masks_run (s : S) (h : MessagePre s) (i : Nat) (hi : i < 32) (u : S) (v : Inv s i u) :
    ∃ z, Exec I (.block x86Masks) u [.addr (src s + off i)] z ∧
      Inv s i z ∧ Masks (s.vg.mem (src s + off i)) z := by
  have load : InRegions (u.vg.rd ++ u.vg.wr) (src s + off i) 1 := by
    rw [v.rd,h.rd]; exact access (n:=32) (by simp) hi
  have b := v.input (src s + off i) (contains hi)
  apply runBlock
  · simp only [x86Masks, spread, List.cons_append, List.nil_append, Nat.reduceEqDiff, ↓reduceIte]
    rw [execBlock_acc]
    x_run [v.r, v.index, load, b, Nat.reduceLeDiff, Nat.reduceEqDiff, or_true, true_or]
    rfl
  · refine ⟨⟨⟨v.rsp, ?_, v.rd, v.wr, v.r, v.mask, v.stack, v.input⟩, v.d, v.index, v.out⟩, ?_⟩
    · intro r hr; refine Eq.trans ?_ (v.saved r hr)
      simp at hr; rcases hr with (_|_|_|_) <;> subst r <;> rfl
    · constructor <;>
        simp only [gpr_setReg, gpr_arithFlags, gpr_setFlags, ↓reduceIte, reduceCtorEq, bitMask] <;>
        bv_decide

def interleave (a b : vec) : vec := ofWords fun i => word (if i % 2 = 0 then a else b) (i / 2)

theorem punpcklwd_step (s : S) (d r : XReg) : Rind.X86_64.exec (.punpcklwd d r) s =
    some { s with vg := s.vg.setXmm d (interleave (s.vg.xmm d) (s.vg.xmm r)) } := by
  simp only [Rind.X86_64.exec, interleave, apply_ite s.vg.xmm]

theorem pack_run (s : S) (h : MessagePre s) (i : Nat) (hi : i < 32) (u : S) (v : Inv s i u)
    (m : Masks (s.vg.mem (src s + off i)) u) :
    ∃ z, Exec I (.block x86Pack) u [.addr (row (dst s) i)] z ∧
      Inv s (i+1) z ∧ I.eval (.vg .ne) z = some (decide (i+1 ≠ 32)) := by
  have rows := contains (a := dst s) (by omega : 16*i+16 ≤ 512)
  have out : InRegions u.vg.wr (row (dst s) i) 16 := ⟨_, by rw [v.wr]; simp, rows⟩
  have al : (row (dst s) i).toNat % 16 = 0 := by
    have := h.poly
    simp only [row, off, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  apply runBlock
  · unfold x86Pack
    rw [execBlock_acc]
    x_run [↓punpcklwd_step, v.d, v.index, v.mask, m.m0, m.m1, m.m2, m.m3, m.m4, m.m5, m.m6, m.m7, out, al]
    rfl
  · refine ⟨⟨⟨v.rsp, ?_, v.rd, v.wr, v.r, v.mask, v.stack.write h.ds rows _,
      v.input.write h.sd rows _⟩, ?_, ?_, ?_⟩, ?_⟩
    · intro r hr; refine Eq.trans ?_ (v.saved r hr)
      simp at hr; rcases hr with (_|_|_|_) <;> subst r <;> rfl
    · change row (dst s) i + 16 = row (dst s) (i+1)
      rw [row, row, Nat.mul_add, Nat.mul_one, BitVec.add_assoc, off, off, BitVec.ofNat_add]; rfl
    · exact (BitVec.ofNat_add (n:=64) i 1).symm
    · refine v.out.next hi _ ?_
      simp only [XBinOp.eval, interleave, dword, qword, word, ofDwords, ofWords, packed, VG.AArch64.ofVHalves,
        bitMask, Nat.reduceMul, Nat.reduceMod, Nat.reduceDiv, Nat.reduceEqDiff, ↓reduceIte]
      bv_decide
    · change some (!(off i + 1 - 32 == 0)) = _
      have e : off i + 1 = off (i+1) := (BitVec.ofNat_add (n:=64) i 1).symm
      have z : off (i+1) = 32 ↔ i+1 = 32 := by rw [BitVec.toNat_eq]; simp [off]; omega
      simp only [e, show ∀ a : Addr, (a == 0) = decide (a = 0) by intro a; exact Bool.eq_iff_iff.mpr (by simp), show off (i+1) - 32 = 0 ↔ off (i+1) = 32 by bv_omega,
        z, ne_eq, decide_not]

def rowTrace (src dst : Addr) (i : Nat) : List Leak := [.addr (src + off i), .addr (row dst i)]

theorem row_run (s : S) (h : MessagePre s) (i : Nat) (hi : i < 32) (u : S) (v : Inv s i u) :
    ∃ z, Exec I (.block x86Row) u (rowTrace (src s) (dst s) i) z ∧
      Inv s (i+1) z ∧ I.eval (.vg .ne) z = some (decide (i+1 ≠ 32)) := by
  obtain ⟨t,e,w,x⟩ := masks_run s h i hi u v
  obtain ⟨z,f,post⟩ := pack_run s h i hi t w x
  cases e with
  | block e => cases f with
    | block f =>
      refine ⟨z,.block ?_,post⟩
      rw [x86Row, VG.execBlock_append, e]
      simp only [Option.bind_some, f, Option.map_some]
      rfl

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
    have w : InRegions u.vg.wr a 16 := ⟨_, by rw [v.wr]; simp, p⟩
    have al : a.toNat % 16 = 0 := by
      have := h.poly
      simp only [a, row, off, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have ea : u.vg.ea { base := .rdi, disp := ((16 * k.val : Nat) : Int) } = a := by
      simp only [State.ea, d, a, row, off, BitVec.ofInt_natCast]
    let t : S := { u with vg := { u.vg with mem := u.vg.mem.writeW a (u.vg.xmm .xmm0) } }
    have vt : Kept s t :=
      { v with stack := v.stack.write h.ds p _, input := v.input.write h.sd p _ }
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

theorem sub8 (p : Addr) : p - 8 - 8 = p - 16 := by bv_decide

theorem below (s : S) (h : MessagePre s) :
    (sp s - 8).toNat + 8 = (sp s).toNat ∧ (sp s - 16).toNat + 16 = (sp s).toNat := by
  have := h.lo
  constructor <;> bv_omega

theorem slots (s : S) : (saves s).Contains (sp s-8) 8 ∧ (saves s).Contains (sp s-16) 8 := by
  constructor <;> (unfold saves Region.Contains; dsimp; bv_omega)

/-- The pushes and the mask. -/
theorem enter_run (s : S) (h : MessagePre s) :
    ∃ z, execBlock I [.push .rbp, .push .rbx, .rip (.movdqa .xmm0) ".rodata.cst16" mask] s =
      some (z, [.addr (sp s-8), .addr (sp s-16), .addr 0]) ∧ Kept s z ∧ z.vg.gpr .rdi = dst s := by
  have lo := h.lo
  have b := below s h
  simp only [sp] at lo b
  have p := stack.push_of s .rbp (by decide) h.wr (by omega)
  let g := stack.grow s.vg (sp s - 8) (8+8) [⟨dst s,512⟩]
  let t : S := { s with vg := setMem g (s.vg.mem.writeW (sp s - 8) (s.vg.gpr .rbp)) }
  have q := stack.push_of t .rbx (n := 16) (rest := [⟨dst s,512⟩]) (by decide) rfl
    (by change s.lo.toNat + 8 ≤ (s.vg.gpr .rsp - 8).toNat; omega)
  have m : Rind.X86_64.static128 mask = some maskVec := by decide
  apply ex_of_eq
  · simp only [VG.execBlock]
    rw [show Rind.X86_64.exec (.push .rbp) s = some t from p]
    simp only
    rw [show Rind.X86_64.exec (.push .rbx) t = _ from q]
    simp only [show ∀ x, Rind.X86_64.exec (.rip (.movdqa .xmm0) ".rodata.cst16" mask) x =
      some { x with vg := x.vg.setXmm .xmm0 maskVec } by intro x; simp only [Rind.X86_64.exec, m, Option.map_some]]
    rfl
  · change [Leak.addr (sp s - 8), .addr (sp s - 8 - 8), .addr 0] = _
    rw [sub8]
  · refine ⟨⟨sub8 _, ?_, rfl, ?_, rfl, rfl, ?_, ?_⟩, rfl⟩
    · intro r hr; simp at hr; rcases hr with (_|_|_|_) <;> subst r <;> rfl
    · change [(⟨sp s - 8 - 8, 24⟩ : Region), ⟨dst s,512⟩] = _
      rw [sub8]
    · intro x _
      change ((s.vg.mem.write (sp s - 8) 8 (s.vg.gpr .rbp)).write (sp s - 8 - 8) 8 (s.vg.gpr .rbx)) x = _
      rw [sub8]; rfl
    · have init : Same ⟨src s,32⟩ s.vg.mem s.vg.mem := fun _ _ => rfl
      have both := (init.write h.ss (slots s).1 (s.vg.gpr .rbp)).write h.ss (slots s).2 (s.vg.gpr .rbx)
      rw [← sub8] at both
      exact both

theorem init_run (s : S) (h : MessagePre s) :
    ∃ z, Exec I (.block x86Init) s
      ([.addr (sp s-8), .addr (sp s-16), .addr 0] ++ fills (dst s) (List.finRange 32)) z ∧
      Inv s 0 z := by
  obtain ⟨u, first, v, d⟩ := enter_run s h
  obtain ⟨t, ef, vt, gt⟩ := fill_run s h (List.finRange 32) u v d
  have last : ∃ z, execBlock I [.vg (.alu32 .xor .rax (.reg .rax)), .nopLong 13] t =
      some (z, []) ∧ Inv s 0 z := by
    apply ex_of_eq (t := [])
    · rw [execBlock_acc]
      x_run [BitVec.setWidth_zero]
      rfl
    · rfl
    · refine ⟨⟨vt.rsp, ?_, vt.rd, vt.wr, vt.r, vt.mask, vt.stack, vt.input⟩, ?_, ?_, fun _ hj => by omega⟩
      · intro r hr; refine Eq.trans ?_ (vt.saved r hr)
        simp at hr; rcases hr with (_|_|_|_) <;> subst r <;> rfl
      · change t.vg.gpr .rdi = dst s + off 0
        rw [gt, d]; exact (BitVec.add_zero _).symm
      · rfl
  obtain ⟨z, el, vz⟩ := last
  refine ⟨z, .block ?_, vz⟩
  unfold x86Init x86Fill
  rw [VG.execBlock_append, VG.execBlock_append, first]
  simp only [Option.bind_some, ef, el, Option.map_some, List.append_nil]

theorem pop_of (u : S) (r : Reg) {k : Nat} {rest : List Region} (hr : r ≠ .rsp)
    (hw : u.vg.wr = ⟨sp u, k+8⟩ :: rest) (hl : (sp u).toNat + 8 < 2^64) :
    Rind.X86_64.exec (.pop r) u =
      some { stack.release u (sp u+8) (sp u) k rest with
        vg := (stack.release u (sp u+8) (sp u) k rest).vg.setReg r (u.vg.mem.read (sp u) 8) } := by
  have e : (sp u + 8).toNat - (sp u).toNat = 8 := by bv_omega
  have l : InRegions (u.vg.rd ++ u.vg.wr) (sp u) 8 :=
    ⟨⟨sp u, k+8⟩, by rw [hw]; simp, by simp [Region.Contains]⟩
  rw [Rind.X86_64.exec, ite_eq_right hr,
    show u.vg.load64 (u.vg.gpr .rsp) = some (u.vg.mem.read (sp u) 8) from ite_eq_left l,
    Option.bind_some, stack.moveSp_up u (sp u + 8) (sp u) (k:=k) (by rw [hw, e]) rfl (by bv_omega)]
  rfl

theorem lose_off (m : VG.Mem) (a y : Addr) (n : Nat) (u : Nat → BitVec 64) (h : ¬ (y-a).toNat < n) :
    lose m a n u y = m y := by
  simp only [lose, h, ↓reduceIte]

/-- What the two pops leave: every byte outside the two slots. -/
theorem leave_run (s : S) (h : MessagePre s) (u : S) (v : Inv s 32 u) :
    ∃ z, Exec I (.block [.pop .rbx, .pop .rbp]) u [.addr (sp s-16), .addr (sp s-8)] z ∧
      Preserved s z ∧ Correct (src s) (dst s) s.vg.mem z.vg.mem 32 := by
  have b := below s h
  have ptr : sp u = sp s - 16 := v.rsp
  have up : sp s - 16 + 8 = sp s - 8 := by bv_decide
  have up' : sp s - 8 + 8 = sp s := by bv_decide
  have inner : (frame s).Contains (sp s-16) 8 ∧ (frame s).Contains (sp s-8) 8 := by
    constructor <;> (unfold frame Region.Contains; dsimp; bv_omega)
  have apart : Mem.Sep (sp s-8) 8 (sp s-16) 8 := by intro x h g; bv_omega
  have rbx : u.vg.mem.read (sp s-16) 8 = s.vg.gpr .rbx := by
    rw [v.stack.read inner.1 (by decide), stacked, readBack _ _ _ _ (by decide)]
  have rbp : u.vg.mem.read (sp s-8) 8 = s.vg.gpr .rbp := by
    rw [v.stack.read inner.2 (by decide), stacked, Mem.read_write_sep apart (by decide),
      readBack _ _ _ _ (by decide)]
  have p := pop_of u .rbx (k := 16) (rest := [⟨dst s,512⟩]) (by decide) (by rw [v.wr, ptr])
    (by rw [ptr]; omega)
  rw [ptr, up, rbx] at p
  let t : S := { stack.release u (sp s-8) (sp s-16) 16 [⟨dst s,512⟩] with
    vg := (stack.release u (sp s-8) (sp s-16) 16 [⟨dst s,512⟩]).vg.setReg .rbx (s.vg.gpr .rbx) }
  have n8 : (sp s-8).toNat - (sp s-16).toNat = 8 := by omega
  have n8' : (sp s).toNat - (sp s-8).toNat = 8 := by omega
  have tm (x : Addr) (hx : ¬ (x - (sp s-16)).toNat < 8) : t.vg.mem x = u.vg.mem x := by
    change lose u.vg.mem (sp s-16) ((sp s-8).toNat - (sp s-16).toNat) u.vg.unknowns x = _
    rw [n8]; exact lose_off _ _ _ _ _ hx
  have tr : t.vg.mem.read (sp s-8) 8 = s.vg.gpr .rbp := by
    rw [← rbp]
    exact Mem.read_congr fun i hi => tm _ (apart _ (by rw [Mem.sub_ofNat_toNat _ (by omega)]; exact hi))
  have q := pop_of t .rbp (k := 8) (rest := [⟨dst s,512⟩]) (by decide) rfl
    (by change (sp s-8).toNat + 8 < _; have := (sp s).isLt; omega)
  rw [show sp t = sp s - 8 from rfl, up', tr] at q
  let z : S := { stack.release t (sp s) (sp s-8) 8 [⟨dst s,512⟩] with
    vg := (stack.release t (sp s) (sp s-8) 8 [⟨dst s,512⟩]).vg.setReg .rbp (s.vg.gpr .rbp) }
  have zm (x : Addr) (hx : ¬ (saves s).Contains x 1) : z.vg.mem x = u.vg.mem x := by
    have far : ¬ (x - (sp s-16)).toNat < 8 ∧ ¬ (x - (sp s-8)).toNat < 8 := by
      unfold saves Region.Contains at hx; dsimp at hx
      constructor <;> bv_omega
    change lose t.vg.mem (sp s-8) ((sp s).toNat - (sp s-8).toNat) t.vg.unknowns x = _
    rw [n8', lose_off _ _ _ _ _ far.2, tm x far.1]
  have run : execBlock I [.pop .rbx, .pop .rbp] u = some (z, [.addr (sp s-16), .addr (sp s-8)]) := by
    simp only [VG.execBlock]
    rw [show Rind.X86_64.exec (.pop .rbx) u = some t from p]
    simp only
    rw [show Rind.X86_64.exec (.pop .rbp) t = some z from q]
    change some (z, [Leak.addr (sp u), Leak.addr (sp t)]) = _
    rw [ptr]; rfl
  have grown : ∀ x, (saves s).Contains x 1 → (frame s).Contains x 1 := by
    intro x hx; unfold saves frame Region.Contains at *; dsimp at *; omega
  refine ⟨z, .block run, ⟨rfl, h.wr.symm, ?_, ?_⟩, ?_⟩
  · intro r hr; simp at hr; rcases hr with (_|_|_|_|_|_) <;> subst r
    · rfl
    · rfl
    all_goals exact v.saved _ (by simp)
  · intro x hx
    have out : ¬ (saves s).Contains x 1 := by
      unfold retSlot saves Region.Contains at *; dsimp at *; bv_omega
    have inside : (frame s).Contains x 1 := by
      unfold retSlot frame Region.Contains at *; dsimp at *; bv_omega
    unfold saves Region.Contains at out; dsimp at out
    rw [zm x (by unfold saves Region.Contains; exact out), v.stack x inside, stacked, Mem.write_apply (by bv_omega),
      Mem.write_apply (by bv_omega)]
  · intro j hj
    rw [← v.out j hj]
    refine Mem.read_congr fun k hk => zm _ fun hx => h.ds _ (grown _ hx) ?_
    have c : Region.Contains ⟨dst s,512⟩ (row (dst s) j) 16 := contains (by omega)
    exact c.byte (by rw [Mem.sub_ofNat_toNat _ (by omega)]; exact hk)

def messageTrace (p r d : Addr) :=
  ([.addr (p-8), .addr (p-16), .addr 0] ++ fills d (List.finRange 32)) ++
    (iterations (rowTrace r d) 0 31 ++ [.addr (p-16), .addr (p-8)])

theorem message_run (s : S) (h : MessagePre s) :
    ∃ z, Exec I x86Message s (messageTrace (sp s) (src s) (dst s)) z ∧
      Preserved s z ∧ Correct (src s) (dst s) s.vg.mem z.vg.mem 32 := by
  obtain ⟨u,e,v⟩ := init_run s h
  obtain ⟨w,f,x⟩ := loop_run (M:=I) _ (Inv s) (row_run s h) v
  obtain ⟨z,g,post⟩ := leave_run s h w x
  exact ⟨z, .seq e (.seq f g), post⟩

theorem message_ct : ConstantTime I MessagePre
    (fun s u => sp s = sp u ∧ src s = src u ∧ dst s = dst u) x86Message := by
  intro s u _ _ _ _ hs hu hp e f
  rw [(e.det (message_run s hs).choose_spec.1).1, (f.det (message_run u hu).choose_spec.1).1,
    hp.1, hp.2.1, hp.2.2]

end Rind.Rust.X86
