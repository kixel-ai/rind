module
public import RindIsa.X86_64.CopyRow
public import Rind.Asm
public import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Offset
@[expose] public section

/-! Execution of the SysV row copy. Each Runs witness fixes the entire leak
trace before quantifying over the entry state, including the secret index,
table, initial destination, and scratch registers. -/
namespace Rind.X86_64.CopyRow
open VG VG.X86_64
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

abbrev S := Rind.X86_64.State
abbrev P := S → S → Prop
abbrev bv := BitVec.ofNat 64

def Runs (c : Prog isa) (A B : P) : Prop :=
  ∃ tr, ∀ o s, A o s → ∃ u, Exec isa c s tr u ∧ B o u

variable {a b : Prog isa} {A B C : P}

theorem Runs.seq (ha : Runs a A B) (hb : Runs b B C) : Runs (.seq a b) A C := by
  obtain ⟨ta, ha⟩ := ha
  obtain ⟨tb, hb⟩ := hb
  refine ⟨ta ++ tb, fun o s h => ?_⟩
  obtain ⟨u, e, hu⟩ := ha o s h
  obtain ⟨v, f, hv⟩ := hb o u hu
  exact ⟨_, .seq e f, hv⟩

theorem Runs.post (ha : Runs a A B) (h : ∀ o s, B o s → C o s) : Runs a A C := by
  obtain ⟨tr, ha⟩ := ha
  refine ⟨tr, fun o s hs => ?_⟩
  obtain ⟨t, e, ht⟩ := ha o s hs
  exact ⟨_, e, h o t ht⟩

def Tested (I : P) (exit again : VG.X86_64.Cond) (more : Bool) : P :=
  fun o s => I o s ∧ VG.X86_64.eval exit s.vg = some (!more) ∧ VG.X86_64.eval again s.vg = some more

theorem scan_runs (I : Nat → P) (n : Nat) {test body : Prog isa} {exit again : VG.X86_64.Cond}
    (check : ∀ j, j ≤ n → Runs test (I j) (Tested (I j) exit again (decide (j < n))))
    (step : ∀ j, j < n → Runs body (I j) (I (j+1))) :
    Runs (scan test body exit again) (I 0) (I n) := by
  have loop : ∀ j, j < n → Runs (.loop (.seq body test) (.vg again)) (I j) (I n) := by
    suffices ∀ k j, j + k = n → j < n →
        Runs (.loop (.seq body test) (.vg again)) (I j) (I n) from
      fun j hj => this (n-j) j (by omega) hj
    intro k
    induction k with
    | zero => intro j eq hj; omega
    | succ k ih =>
      intro j eq hj
      obtain ⟨t, ht⟩ := (step j hj).seq (check (j+1) hj)
      by_cases h : j+1 < n
      · obtain ⟨u, hu⟩ := ih (j+1) (by omega) h
        refine ⟨t ++ .branch true :: u, fun o s hs => ?_⟩
        obtain ⟨v, e, hv, -, he⟩ := ht o s hs
        obtain ⟨w, f, hw⟩ := hu o v hv
        simp [h] at he
        exact ⟨_, .loopNext e he f, hw⟩
      · refine ⟨t ++ [.branch false], fun o s hs => ?_⟩
        obtain ⟨v, e, hv, -, he⟩ := ht o s hs
        simp [h] at he
        exact ⟨_, .loopExit e he, by rwa [show n = j+1 by omega]⟩
  obtain ⟨tt, h⟩ := check 0 (by omega)
  by_cases hn : 0 < n
  · obtain ⟨tb, hb⟩ := loop 0 hn
    refine ⟨tt ++ .branch false :: tb, fun o s hs => ?_⟩
    obtain ⟨u, e, hu, he, -⟩ := h o s hs
    obtain ⟨v, f, hv⟩ := hb o u hu
    simp [hn] at he
    exact ⟨_, .seq e (.iteF he f), hv⟩
  · have : n = 0 := by omega
    subst n
    refine ⟨tt ++ [.branch true], fun o s hs => ?_⟩
    obtain ⟨u, e, hu, he, -⟩ := h o s hs
    exact ⟨_, .seq e (.iteT (by simpa [Rind.X86_64.eval] using he) (.block rfl)), hu⟩

/-- The five public inputs. sp is the bottom of the 16-byte stack frame. -/
structure Public where
  z : Addr
  table : Addr
  sp : Addr
  w : Nat
  h : Nat

namespace Public
def dest (p : Public) : Region := ⟨p.z, 8 * p.w⟩
def src (p : Public) : Region := ⟨p.table, p.h * (8 * p.w)⟩
def stack (p : Public) : Region := ⟨p.sp, 16⟩
def dst (p : Public) (c : Nat) := p.z + bv c
def ptr (p : Public) (r c : Nat) := p.table + bv (r * (8 * p.w) + c)
end Public

def saved (s : S) :=
  (s.vg.gpr .rbx, s.vg.gpr .rbp, s.vg.gpr .r12, s.vg.gpr .r13, s.vg.gpr .r14, s.vg.gpr .r15)

def idx (o : S) := (o.vg.gpr .r8).toNat

structure Bounds (p : Public) : Prop where
  width : 8 * p.w < 2^64
  height : p.h < 2^64
  bytes : p.h * (8 * p.w) < 2^64
  space : p.sp.toNat + 16 < 2^64
  disj : p.stack.Disjoint p.dest
  sep : ∀ r ∈ [p.stack, p.dest], p.src.Disjoint r

structure Entry (p : Public) (o : S) : Prop extends Bounds p where
  lo : o.lo.toNat ≤ p.sp.toNat
  sp : o.vg.gpr .rsp = p.sp + 16#64
  z : o.vg.gpr .rdi = p.z
  table : o.vg.gpr .rsi = p.table
  h : o.vg.gpr .rdx = bv p.h
  w : o.vg.gpr .rcx = bv p.w
  rd : o.vg.rd = [p.src]
  wr : o.vg.wr = [⟨p.sp + 16#64, 0⟩, p.dest]

structure Core (p : Public) (o s : S) : Prop where
  entry : Entry p o
  keep : saved s = saved o
  sp : s.vg.gpr .rsp = p.sp
  table : s.vg.gpr .rsi = p.table
  h : s.vg.gpr .rdx = bv p.h
  w : s.vg.gpr .rcx = bv p.w
  rd : s.vg.rd = [p.src]
  wr : s.vg.wr = [p.stack, p.dest]
  frame : VG.Frame [p.stack, p.dest] o.vg.mem s.vg.mem
  sel : s.vg.mem.readW p.sp 64 = o.vg.gpr .r8
  out : s.vg.mem.readW (p.sp + 8#64) 64 = p.z

variable {p : Public} {o s : S} {r c n : Nat}

theorem src_ok (h : Bounds p) (hr : r < p.h) (hc : c + n ≤ 8 * p.w) :
    p.src.Contains (p.ptr r c) n := by
  have he := Nat.mul_le_mul_right (8 * p.w) hr
  rw [Nat.succ_mul] at he
  have := h.bytes
  unfold Public.src Region.Contains Public.ptr
  dsimp only
  rw [Mem.sub_ofNat_toNat _ (by omega)]
  omega

theorem dst_ok (h : Bounds p) (hc : c + n ≤ 8 * p.w) :
    p.dest.Contains (p.dst c) n := by
  unfold Public.dest Region.Contains Public.dst
  dsimp only
  rw [Mem.sub_ofNat_toNat _ (by have := h.width; omega)]
  exact hc

theorem Core.store (h : Core p o s) {w : Nat} (v : BitVec w)
    (hc : c + w / 8 ≤ 8 * p.w) :
    Core p o {s with vg := {s.vg with mem := s.vg.mem.writeW (p.dst c) v}} := by
  have d := dst_ok h.entry.toBounds hc
  refine { h with frame := h.frame.writeW (by simp) v d, sel := ?_, out := ?_ }
  · exact (Mem.readW_writeW_sep (h.entry.disj.sep (by simp [Public.stack, Region.Contains]) d)
      (by decide)).trans h.sel
  · exact (Mem.readW_writeW_sep (h.entry.disj.sep (by simp [Public.stack, Region.Contains]) d)
      (by decide)).trans h.out

/-- Accumulators contain zero until the matching row has been scanned. -/
def held (p : Public) (o : S) (r c w : Nat) : BitVec w :=
  if idx o < r then o.vg.mem.readW (p.ptr (idx o) c) w else 0

def Prefix (p : Public) (o : S) (c : Nat) (m : VG.Mem) : Prop :=
  ∀ i < c, m (p.dst i) = if idx o < p.h then o.vg.mem (p.ptr (idx o) i) else 0

theorem ptr_add (p : Public) (r c d : Nat) : p.ptr r (c+d) = p.ptr r c + bv d := by
  simp only [Public.ptr, ← Nat.add_assoc, BitVec.ofNat_add, BitVec.add_assoc]

theorem Prefix.before {m : VG.Mem} (q : Prefix p o c m) {w : Nat} (v : BitVec w)
    (hc : c + w / 8 < 2^64) : Prefix p o c (m.writeW (p.dst c) v) := by
  intro i hi
  refine Eq.trans (Mem.write_apply ?_) (q i hi)
  unfold Public.dst
  rw [Offset.lt_iff _ _ (by omega), Mem.sub_ofNat_toNat _ (by omega)]
  omega

theorem Prefix.extend {m : VG.Mem} (q : Prefix p o c m) (n : Nat) (hc : c + n < 2^64) :
    Prefix p o (c+n) (m.writeW (p.dst c) (held p o p.h c (8*n))) := by
  intro i hi
  by_cases h : i < c
  · exact q.before _ (by rw [Nat.mul_div_cancel_left _ (by decide : 0 < 8)]; exact hc) i h
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
  have hj : j < n := by omega
  have sub : (p.dst (c+j) - p.dst c).toNat = j := by
    unfold Public.dst
    rw [Offset.add_ofNat_add_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have div : 8*n/8 = n := Nat.mul_div_cancel_left _ (by decide)
  unfold Mem.writeW held Mem.readW
  rw [div]
  simp only [Mem.write, sub, div, hj,
    ↓reduceIte, BitVec.setWidth_eq]
  split
  · rw [Mem.extractLsb'_read _ _ hj, ptr_add]
  · simp

theorem block {is : List Rind.X86_64.Instr} {tr : List Leak} {u : S} {Q : S → Prop}
    (e : execBlock isa is s = some (u, tr)) (h : Q u) :
    ∃ t, Exec isa (.block is) s tr t ∧ Q t := ⟨_, .block e, h⟩

theorem low_slot (p : Public) : p.stack.Contains p.sp 8 := by
  simp [Public.stack, Region.Contains]

theorem high_slot (p : Public) : p.stack.Contains (p.sp + 8#64) 8 := by
  simp [Public.stack, Region.Contains, Offset.add_sub_cancel_left]

theorem shifts (h : Bounds p) :
    (p.sp + 16#64).toNat = p.sp.toNat + 16 ∧ (p.sp + 8#64).toNat = p.sp.toNat + 8 ∧
    p.sp + 16#64 - 8#64 = p.sp + 8#64 ∧ p.sp + 8#64 + 8#64 = p.sp + 16#64 := by
  have := h.space
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by simp; omega)]; rfl
  · rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by simp; omega)]; rfl
  · rw [BitVec.sub_eq_iff_eq_add, BitVec.add_assoc]; rfl
  · rw [BitVec.add_assoc]; rfl

def Ready (p : Public) : P := fun o s => Core p o s ∧
  s.vg.zf = some (decide (p.w = 18))

theorem enter_runs (p : Public) : Runs enter (fun o s => Entry p o ∧ s = o) (Ready p) := by
  refine ⟨[.addr (p.sp + 8#64), .addr p.sp], ?_⟩
  rintro o s ⟨h, eq⟩
  subst s
  obtain ⟨a,b,d,-⟩ := shifts h.toBounds
  have l := h.lo
  have h1 : InRegions [⟨p.sp + 8#64, 8⟩, p.dest] (p.sp + 8#64) 8 :=
    ⟨_, .head _, Region.contains_self _ _⟩
  have h2 : InRegions [⟨p.sp, 16⟩, p.dest] p.sp 8 := ⟨_, .head _, low_slot p⟩
  have e : (bv p.w - 18 == 0) = decide (p.w = 18) :=
    Offset.ofNat_sub_ofNat_beq (by have := h.width; omega) (by decide)
  apply block
  case e =>
    simp [enter, execBlock, isa, Rind.X86_64.exec, Rind.X86_64.addrs, VG.X86_64.exec,
      VG.X86_64.addrs, execAlu, readSrc, srcAddrs, moveSp, claimed, VG.X86_64.State.store64,
      VG.X86_64.State.setReg, h.sp, h.wr, h.z, h.w, d, a, b, h1, h2, l, -BitVec.toNat_add, -BitVec.toNat_sub,
      BitVec.add_sub_cancel,
      show o.lo.toNat ≤ p.sp.toNat + 8 by omega]
    <;> rfl
  refine ⟨⟨h, rfl, rfl, h.table, h.h, h.w, h.rd, rfl, ?_, ?_, ?_⟩, ?_⟩
  · exact ((VG.Frame.refl [p.stack, p.dest] o.vg.mem).writeW (.head _) p.z
      (high_slot p)).writeW (.head _) _ (low_slot p)
  · exact Mem.readW_writeW_self64 _ _ _
  · have sep : VG.Mem.Sep (p.sp+8#64) 8 p.sp 8 := by
      simpa using Offset.sep p.sp (d := 8) (e := 0) (n := 8) (k := 8) (by decide)
        (by decide) (by decide)
    exact (Mem.readW_writeW_sep (w := 64) (w' := 64) (v := o.vg.gpr .r8)
      (m := o.vg.mem.writeW (p.sp+8#64) p.z) sep (by decide)).trans (Mem.readW_writeW_self64 _ _ _)
  · exact congrArg some e

structure Result (p : Public) (o u : S) : Prop where
  keep : saved u = saved o
  sp : u.vg.gpr .rsp = o.vg.gpr .rsp
  frame : VG.Frame [p.stack, p.dest] o.vg.mem u.vg.mem
  bytes : Prefix p o (8*p.w) u.vg.mem

theorem release_frame {m : VG.Mem} {a : Addr} (u : Nat → BitVec 64)
    (ha : p.stack.Contains a 8) : VG.Frame [p.stack] m (lose m a 8 u) := by
  intro x hx
  exact ite_eq_right (fun e => hx _ (.head _) (ha.byte e))

def Done (p : Public) : P := fun o s => Core p o s ∧ Prefix p o (8*p.w) s.vg.mem

theorem leave_runs (p : Public) : Runs leave (Done p) (Result p) := by
  refine ⟨[.addr p.sp, .addr (p.sp + 8#64)], ?_⟩
  rintro o s ⟨h, q⟩
  obtain ⟨a,b,-,d⟩ := shifts h.entry.toBounds
  have h1 : InRegions ([p.src] ++ [p.stack, p.dest]) p.sp 8 :=
    ⟨_, by simp, low_slot p⟩
  have h2 : InRegions ([p.src] ++ [⟨p.sp + 8#64, 8⟩, p.dest]) (p.sp + 8#64) 8 :=
    ⟨⟨p.sp + 8#64, 8⟩, by simp, Region.contains_self _ _⟩
  have f := (release_frame (m := s.vg.mem) s.vg.unknowns (low_slot p)).trans
    (release_frame (fun i => s.vg.unknowns (i + 2)) (high_slot p))
  apply block
  case e =>
    simp [leave, execBlock, isa, Rind.X86_64.exec, Rind.X86_64.addrs, VG.X86_64.exec,
      VG.X86_64.addrs, moveSp, claimed, VG.X86_64.State.load64, VG.X86_64.State.setReg,
      h.sp, h.wr, h.rd, d, a, b, -BitVec.toNat_add, Public.stack,
      show ¬p.sp.toNat + 8 ≤ p.sp.toNat by omega,
      show ¬p.sp.toNat + 16 ≤ p.sp.toNat + 8 by omega,
      show p.sp.toNat + 16 - (p.sp.toNat + 8) = 8 by omega,
      show p.sp.toNat + 8 < p.sp.toNat + 16 by omega, show InRegions [p.src, ⟨p.sp,16⟩, p.dest] p.sp 8 from h1,
      show InRegions [p.src, ⟨p.sp+8#64,8⟩, p.dest] (p.sp+8#64) 8 from h2]
    <;> rfl
  refine ⟨h.keep, h.entry.sp.symm, h.frame.trans (f.mono (rs' := [p.stack,p.dest]) (by simp)), ?_⟩
  intro i hi
  exact (f _ (by
    intro r hr; simp at hr; subst r
    exact h.entry.disj.symm _ (dst_ok h.entry.toBounds (n := 1) hi))).trans (q i hi)

theorem Core.same {t : S} (h : Core p o s) (k : saved t = saved s)
    (sp : t.vg.gpr .rsp = s.vg.gpr .rsp) (tab : t.vg.gpr .rsi = s.vg.gpr .rsi)
    (hh : t.vg.gpr .rdx = s.vg.gpr .rdx) (ww : t.vg.gpr .rcx = s.vg.gpr .rcx)
    (rd : t.vg.rd = s.vg.rd) (wr : t.vg.wr = s.vg.wr) (m : t.vg.mem = s.vg.mem) :
    Core p o t :=
  ⟨h.entry, k.trans h.keep, sp.trans h.sp, tab.trans h.table, hh.trans h.h, ww.trans h.w,
    rd.trans h.rd, wr.trans h.wr, by rw [m]; exact h.frame, by rw [m, h.sel], by rw [m, h.out]⟩

theorem Core.load (h : Core p o s) {w : Nat} (hr : r < p.h) (hc : c + w / 8 ≤ 8 * p.w)
    (hw : w / 8 < 2^64) :
    InRegions (s.vg.rd ++ s.vg.wr) (p.ptr r c) (w/8) ∧
      s.vg.mem.readW (p.ptr r c) w = o.vg.mem.readW (p.ptr r c) w := by
  have ok := src_ok h.entry.toBounds hr hc
  exact ⟨⟨p.src, by simp [h.rd], ok⟩, h.frame.readW ok h.entry.sep hw⟩

theorem Core.slots (h : Core p o s) :
    InRegions (s.vg.rd ++ s.vg.wr) p.sp 8 ∧ InRegions (s.vg.rd ++ s.vg.wr) (p.sp+8#64) 8 :=
  ⟨⟨p.stack, by simp [h.wr], low_slot p⟩, ⟨p.stack, by simp [h.wr], high_slot p⟩⟩

theorem Core.write (h : Core p o s) (hc : c + n ≤ 8 * p.w) :
    InRegions s.vg.wr (p.dst c) n := ⟨p.dest, by simp [h.wr], dst_ok h.entry.toBounds hc⟩

theorem succ_ptr (p : Public) (r c : Nat) :
    p.ptr r c + bv p.w * 8 = p.ptr (r+1) c := by
  rw [Public.ptr, Public.ptr, Nat.succ_mul r, Nat.add_right_comm (r * _) (8 * p.w) c,
    bv, BitVec.ofNat_add (r * (8*p.w) + c), BitVec.add_assoc, Nat.mul_comm 8 p.w, BitVec.ofNat_mul]
  rfl

theorem sel_eq (o : S) (hr : r < 2^64) : (bv r = o.vg.gpr .r8) ↔ idx o = r := by
  constructor
  · intro e
    rw [idx, ← e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr]
  · intro e
    rw [← e, idx, bv, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem held_step {w : Nat} :
    held p o r c w ||| (if idx o = r then o.vg.mem.readW (p.ptr r c) w else 0) =
      held p o (r+1) c w := by
  by_cases e : idx o = r
  · simp [held, e]
  · simp [held, e, show idx o < r + 1 ↔ idx o < r by omega]

structure AtRow (p : Public) (c r : Nat) (o s : S) : Prop extends Core p o s where
  doneBytes : Prefix p o c s.vg.mem
  num : s.vg.gpr .r10 = bv r
  ptr : s.vg.gpr .r11 = p.ptr r c

theorem rows_runs (I : Nat → P) (p : Public) (body : Prog isa)
    (inv : ∀ j o s, I j o s → Core p o s ∧ s.vg.gpr .r10 = bv j)
    (flags : ∀ j o s, I j o s → ∀ a b c d, I j o {s with vg := s.vg.setFlags a b c d})
    (step : ∀ j, j < p.h → Runs body (I j) (I (j+1))) :
    Runs (rows body) (I 0) (I p.h) := by
  refine scan_runs I p.h ?_ step
  intro j hj
  refine ⟨[], fun o s h => ?_⟩
  obtain ⟨k, num⟩ := inv j o s h
  have hh := k.entry.height
  apply block
  · rfl
  refine ⟨flags j o s h _ _ _ _, ?_, ?_⟩ <;>
    simp [VG.X86_64.eval, arithFlags, VG.X86_64.State.setFlags, k.h, num, bv,
      Nat.mod_eq_of_lt hh, Nat.mod_eq_of_lt (show j < 2^64 by omega)]

structure Column (p : Public) (j : Nat) (o s : S) : Prop extends Core p o s where
  doneBytes : Prefix p o (8*j) s.vg.mem
  col : s.vg.gpr .r9 = bv j

structure ScalarInv (p : Public) (j r : Nat) (o s : S) : Prop extends AtRow p (8*j) r o s where
  col : s.vg.gpr .r9 = bv j
  acc : s.vg.mem.readW (p.dst (8*j)) 64 = held p o r (8*j) 64

theorem dst_eq (p : Public) (j : Nat) : p.z + bv j * 8 = p.dst (8*j) := by
  rw [Public.dst, Nat.mul_comm, bv, BitVec.ofNat_mul]; rfl

theorem start_eq (p : Public) (j : Nat) : p.table + bv j * 8 = p.ptr 0 (8*j) := by
  rw [Public.ptr, Nat.zero_mul, Nat.zero_add, Nat.mul_comm, bv, BitVec.ofNat_mul]; rfl

theorem scalar_step (hj : n < p.w) (hr : r < p.h) :
    Runs scalar (ScalarInv p n r) (ScalarInv p n (r+1)) := by
  refine ⟨[.addr p.sp, .addr (p.ptr r (8*n)), .addr (p.sp+8#64), .addr (p.dst (8*n))], fun o s h => ?_⟩
  have hc : 8*n + 8 ≤ 8*p.w := by omega
  obtain ⟨ok, read⟩ := h.toCore.load (w := 64) hr hc (by decide)
  have write := h.toCore.write hc
  have eq := sel_eq o (r := r) (Nat.lt_trans hr h.entry.height)
  have he : (bv r - o.vg.gpr .r8 = 0#64) ↔ idx o = r := by
    rw [BitVec.sub_eq_iff_eq_add, BitVec.zero_add, eq]
  have hm := h.toCore.store (held p o (r+1) (8*n) 64) hc
  have hw := h.entry.width
  by_cases hit : idx o = r
  all_goals
    have acc := held_step (p := p) (o := o) (r := r) (c := 8*n) (w := 64)
    simp [hit] at acc
    rw [← acc] at hm
    apply block
    case e =>
      simp [scalar, execBlock, isa, Rind.X86_64.exec, Rind.X86_64.addrs, VG.X86_64.exec,
        VG.X86_64.addrs, execAlu, readSrc, srcAddrs, execCmov, VG.X86_64.eval,
        VG.X86_64.State.setReg, VG.X86_64.State.ea, VG.X86_64.State.setFlags, arithFlags,
        VG.X86_64.State.load64, VG.X86_64.State.store64, indexed, advance,
        h.sp, h.num, h.ptr, h.col, h.w, h.toCore.slots.1, h.toCore.slots.2,
        h.sel, h.out, ok, read, write, dst_eq, h.acc, he, hit, succ_ptr,
        show p.z + bv n * 8#64 = p.dst (8*n) from dst_eq p n]
      <;> rfl
    refine ⟨⟨hm.same rfl rfl rfl rfl rfl rfl rfl rfl, h.doneBytes.before _ (by omega),
      ?_, ?_⟩, h.col, (Mem.readW_writeW_self64 _ _ _).trans acc⟩
    all_goals first | rfl | exact succ_ptr _ _ _ | (rw [bv, BitVec.ofNat_add]; rfl)

theorem prefix_last {m : VG.Mem} (q : Prefix p o c m) (hc : c+8 < 2^64)
    (e : m.readW (p.dst c) 64 = held p o p.h c 64) : Prefix p o (c+8) m := by
  have he : m.writeW (p.dst c) (held p o p.h c (8*8)) = m := by
    rw [← e]
    funext x
    by_cases h : (x - p.dst c).toNat < 8
    · change (m.write (p.dst c) 8 (m.read (p.dst c) 8)) x = _
      rw [Mem.write, ite_eq_left h, Mem.extractLsb'_read _ _ h, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    · exact Mem.write_apply h
  exact he ▸ q.extend 8 hc

theorem scalar_column (hj : n < p.w) :
    Runs (.seq (.block [savedOut, .storeImm (indexed .rax) 0]) <| .seq startRow <|
      .seq (rows scalar) (.block [.inc .r9])) (Column p n) (Column p (n+1)) := by
  have init : Runs (.seq (.block [savedOut, .storeImm (indexed .rax) 0]) startRow)
      (Column p n) (ScalarInv p n 0) := by
    refine ⟨[.addr (p.sp+8#64), .addr (p.dst (8*n))], fun o s h => ?_⟩
    have hc : 8*n+8 ≤ 8*p.w := by omega
    have hw := h.entry.width
    have write := h.toCore.write hc
    have hm := h.toCore.store (0#64) hc
    have first : ∃ t, Exec isa (.block [savedOut, .storeImm (indexed .rax) 0]) s
        [.addr (p.sp+8#64), .addr (p.dst (8*n))] t ∧ Column p n o t ∧
        t.vg.mem.readW (p.dst (8*n)) 64 = 0 := by
      apply block
      · simp [savedOut, indexed, execBlock, isa, Rind.X86_64.exec, Rind.X86_64.addrs,
          VG.X86_64.exec, VG.X86_64.addrs, VG.X86_64.State.setReg, VG.X86_64.State.ea,
          readSrc, srcAddrs, VG.X86_64.State.load64, VG.X86_64.State.store64, h.sp, h.col,
          h.toCore.slots.2, h.out, dst_eq, write,
          show p.z + bv n * 8#64 = p.dst (8*n) from dst_eq p n]
        <;> rfl
      exact ⟨⟨hm.same rfl rfl rfl rfl rfl rfl rfl rfl, h.doneBytes.before _ (by omega), h.col⟩,
        Mem.readW_writeW_self64 _ _ _⟩
    obtain ⟨t, e, ht, zero⟩ := first
    have second : ∃ u, Exec isa startRow t [] u ∧ ScalarInv p n 0 o u := by
      apply block
      · rfl
      refine ⟨⟨ht.toCore.same rfl rfl rfl rfl rfl rfl rfl rfl, ht.doneBytes, ?_, ?_⟩, ht.col, ?_⟩
      · simp [arithFlags, VG.X86_64.State.setReg, VG.X86_64.State.setFlags, bv]
      · simpa [arithFlags, VG.X86_64.State.setReg, VG.X86_64.State.setFlags,
          VG.X86_64.State.ea, indexed, ht.table, ht.col] using start_eq p n
      · exact zero
    obtain ⟨u, f, hu⟩ := second
    exact ⟨_, .seq e f, hu⟩
  have loop := rows_runs (ScalarInv p n) p scalar (fun _ _ _ h => ⟨h.toCore, h.num⟩)
    (fun _ _ _ h _ _ _ _ => ⟨⟨h.toCore.same rfl rfl rfl rfl rfl rfl rfl rfl,
      h.doneBytes, h.num, h.ptr⟩, h.col, h.acc⟩) (fun _ hr => scalar_step hj hr)
  have last : Runs (.block [.inc .r9]) (ScalarInv p n p.h) (Column p (n+1)) := by
    refine ⟨[], fun o s h => ?_⟩
    have := h.entry.width
    apply block
    · rfl
    refine ⟨h.toCore.same rfl rfl rfl rfl rfl rfl rfl rfl, ?_, ?_⟩
    · rw [Nat.mul_succ]
      exact prefix_last h.doneBytes (by omega) h.acc
    · change s.vg.gpr .r9 + 1 = _
      rw [h.col, bv, BitVec.ofNat_add]; rfl
  obtain ⟨tr, run⟩ := init.seq (loop.seq last)
  refine ⟨tr, fun o s h => ?_⟩
  obtain ⟨u, e, hu⟩ := run o s h
  cases e with
  | seq f g => cases f with
    | seq f₁ f₂ => exact ⟨_, by rw [List.append_assoc]; exact .seq f₁ (.seq f₂ g), hu⟩

theorem tail_runs (hj : n ≤ p.w) : Runs tail (Column p n) (Done p) := by
  have run : Runs tail (Column p (n+0)) (Column p (n+(p.w-n))) := by
    apply scan_runs (fun j => Column p (n+j)) (p.w-n)
    · intro j hj'
      refine ⟨[], fun o s h => ?_⟩
      have := h.entry.width
      have eq : n+j < p.w ↔ j < p.w-n := by omega
      apply block
      · rfl
      refine ⟨⟨h.toCore.same rfl rfl rfl rfl rfl rfl rfl rfl, h.doneBytes, h.col⟩, ?_, ?_⟩ <;>
        simp [VG.X86_64.eval, arithFlags, VG.X86_64.State.setFlags, h.col, h.w, bv,
          Nat.mod_eq_of_lt (show p.w < 2^64 by omega), Nat.mod_eq_of_lt (show n+j < 2^64 by omega), eq]
    · intro j hj'
      exact scalar_column (n := n+j) (by omega)
  rw [Nat.add_sub_of_le hj] at run
  exact run.post fun _ _ h => ⟨h.toCore, h.doneBytes⟩

/-! Vector scan. Each YMM holds a 32-byte chunk, with another 16 bytes in
XMM9 on the fixed-width path. -/
def dup (x : Addr) : BitVec 128 := x ++ x

theorem qdup (x : Addr) : qword (dup x) 0 = x ∧ qword (dup x) 1 = x := by
  exact ⟨BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_left⟩

theorem cmp_dup (x y : Addr) :
    eqQ (dup x) (dup y) = if x = y then -1 else 0 := by
  simp only [eqQ, (qdup x).1, (qdup x).2, (qdup y).1, (qdup y).2]
  split <;> rfl

def Both (s : S) (x : XReg) (v : BitVec 128) : Prop := s.vg.xmm x = v ∧ s.vg.ymmHi x = v

def Consts (o s : S) : Prop :=
  Both s .xmm4 (dup (o.vg.gpr .r8)) ∧ Both s .xmm8 (dup 1)

structure Group (p : Public) (wide : Bool) (j : Nat) (o s : S) : Prop extends Core p o s where
  doneBytes : Prefix p o (8*j) s.vg.mem
  col : wide = false → s.vg.gpr .r9 = bv j
  consts : Consts o s

structure Vectors (p : Public) (wide : Bool) (j r : Nat) (o s : S) : Prop where
  a : s.vg.ymm .xmm0 = held p o r (8*j+0) 256
  b : s.vg.ymm .xmm1 = held p o r (8*j+32) 256
  c : s.vg.ymm .xmm2 = held p o r (8*j+64) 256
  d : s.vg.ymm .xmm3 = held p o r (8*j+96) 256
  e : wide = true → s.vg.xmm .xmm9 = held p o r (8*j+128) 128

structure VecInv (p : Public) (wide : Bool) (j r : Nat) (o s : S) : Prop extends Group p wide j o s where
  num : s.vg.gpr .r10 = bv r
  ptr : s.vg.gpr .r11 = p.ptr r (8*j)
  count : Both s .xmm5 (dup (bv r))
  acc : Vectors p wide j r o s

theorem cat256 (x : BitVec 256) : x.extractLsb' 128 128 ++ x.extractLsb' 0 128 = x := by
  exact BitVec.extractLsb'_append_extractLsb' (w := 128) (len := 128)

theorem merge256 (a b : BitVec 128) (x : BitVec 256) (hit : Prop) [Decidable hit] :
    (a ||| (x.extractLsb' 128 128 &&& (if hit then -1 else 0))) ++
    (b ||| (x.extractLsb' 0 128 &&& (if hit then -1 else 0))) =
    (a ++ b) ||| (if hit then x else 0) := by
  split
  · rw [show (-1 : BitVec 128) = BitVec.allOnes 128 by decide]
    simp only [BitVec.and_allOnes]
    rw [← BitVec.or_append, cat256]
  · simp

def mask (o : S) (r : Nat) : BitVec 128 := if idx o = r then -1 else 0

def masked (g : VG.X86_64.State) (x : XReg) (l : VLen) (lo hi : BitVec 128) :=
  let a := lo &&& g.xmm .xmm6
  let b := hi &&& g.ymmHi .xmm6
  ((g.setV l .xmm7 lo hi).setV l .xmm7 a b).setV l x (g.xmm x ||| a) (g.ymmHi x ||| b)

def mix (s : S) (x : XReg) (v : BitVec 256) : S :=
  {s with vg := masked s.vg x .l256 (v.extractLsb' 0 128) (v.extractLsb' 128 128)}

def mix2 (s : S) (v : BitVec 128) : S := {s with vg := masked s.vg .xmm9 .l128 v 0}

theorem mix_run (h : Core p o s) (hr : r < p.h) (hp : s.vg.gpr .r11 = p.ptr r c)
    (x : XReg) (hx : x ≠ .xmm7) (d : Nat) (hd : c+d+32 ≤ 8*p.w) :
    Exec isa (accumulate x d) s [.addr (p.ptr r (c+d))]
      (mix s x (o.vg.mem.readW (p.ptr r (c+d)) 256)) := by
  obtain ⟨ok, read⟩ := h.load (w := 256) hr hd (by decide)
  have ea : s.vg.gpr .r11 + BitVec.ofInt 64 d = p.ptr r (c+d) := by
    rw [hp, ptr_add]; rfl
  apply Exec.block
  simp only [accumulate, execBlock, isa, Rind.X86_64.exec, Rind.X86_64.addrs, VG.X86_64.exec,
    VG.X86_64.addrs, VG.X86_64.State.load256, VG.X86_64.State.ea, ea, ok, ↓reduceIte,
    read, Option.map_some, VOp.exec, VBinOp.sse, VG.X86_64.State.lane, XBinOp.eval, mix,
    masked, VG.X86_64.State.setV, hx, reduceCtorEq, List.map_cons, List.map_nil,
    List.append_nil, List.nil_append]
  <;> rfl

theorem mix2_run (h : Core p o s) (hr : r < p.h) (hp : s.vg.gpr .r11 = p.ptr r c)
    (hd : c+128+16 ≤ 8*p.w) :
    Exec isa (accumulate .xmm9 128 .l128) s [.addr (p.ptr r (c+128))]
      (mix2 s (o.vg.mem.readW (p.ptr r (c+128)) 128)) := by
  obtain ⟨ok, read⟩ := h.load (w := 128) hr hd (by decide)
  have ea : s.vg.gpr .r11 + BitVec.ofInt 64 128 = p.ptr r (c+128) := by
    rw [hp, ptr_add]; rfl
  apply Exec.block
  simp only [accumulate, execBlock, isa, Rind.X86_64.exec, Rind.X86_64.addrs, VG.X86_64.exec,
    VG.X86_64.addrs, VG.X86_64.State.load128, VG.X86_64.State.ea, ea, ok, ↓reduceIte, read,
    Option.map_some, List.map_cons, List.map_nil, List.append_nil, List.nil_append]
  <;> rfl

theorem mix_hit {x : XReg} (h : Both s .xmm6 (mask o r))
    (a : s.vg.ymm x = held p o r c 256) :
    (mix s x (o.vg.mem.readW (p.ptr r c) 256)).vg.ymm x = held p o (r+1) c 256 := by
  simp only [mix, masked, VG.X86_64.State.ymm, VG.X86_64.State.setV, ↓reduceIte,
    h.1, h.2, mask, merge256]
  rw [← held_step, ← a]; rfl

theorem mix2_hit (h : Both s .xmm6 (mask o r))
    (a : s.vg.xmm .xmm9 = held p o r c 128) :
    (mix2 s (o.vg.mem.readW (p.ptr r c) 128)).vg.xmm .xmm9 = held p o (r+1) c 128 := by
  simp only [mix2, masked, VG.X86_64.State.setV, ↓reduceIte, h.1, mask, a, ← held_step
    (p := p) (o := o) (r := r) (c := c) (w := 128)]
  split
  · rw [show (-1 : BitVec 128) = BitVec.allOnes 128 by decide, BitVec.and_allOnes]
  · simp

theorem add_dup (r : Nat) : XBinOp.paddq.eval (dup (bv r)) (dup 1) = dup (bv (r+1)) := by
  rw [XBinOp.eval, (qdup _).1, (qdup _).2, (qdup _).1, (qdup _).2, bv, BitVec.ofNat_add]
  rfl

def length (wide : Bool) : Nat := if wide then 18 else 16

/-- After each masked load, exactly the first k accumulators include row r. -/
structure Scanning (p : Public) (wide : Bool) (n r k : Nat) (o s : S) : Prop extends Group p wide n o s where
  num : s.vg.gpr .r10 = bv r
  ptr : s.vg.gpr .r11 = p.ptr r (8*n)
  count : Both s .xmm5 (dup (bv r))
  bits : Both s .xmm6 (mask o r)
  a : s.vg.ymm .xmm0 = held p o (if 0 < k then r+1 else r) (8*n+0) 256
  b : s.vg.ymm .xmm1 = held p o (if 1 < k then r+1 else r) (8*n+32) 256
  c : s.vg.ymm .xmm2 = held p o (if 2 < k then r+1 else r) (8*n+64) 256
  d : s.vg.ymm .xmm3 = held p o (if 3 < k then r+1 else r) (8*n+96) 256
  e : wide = true → s.vg.xmm .xmm9 = held p o r (8*n+128) 128

variable {wide : Bool}

theorem compare_run (hr : r < p.h) :
    Runs (.block [.vpcmpeqq .xmm6 .xmm4 .xmm5]) (VecInv p wide n r) (Scanning p wide n r 0) := by
  refine ⟨[], fun o s h => ?_⟩
  let g := s.vg
  let t := {s with vg := g.setV .l256 .xmm6 (eqQ (g.xmm .xmm4) (g.xmm .xmm5)) (eqQ (g.ymmHi .xmm4) (g.ymmHi .xmm5))}
  have eq : (o.vg.gpr .r8 = bv r) ↔ idx o = r := eq_comm.trans (sel_eq o (Nat.lt_trans hr h.entry.height))
  have m : Both t .xmm6 (mask o r) := by
    simp [Both, t, g, VG.X86_64.State.setV, h.consts.1.1, h.consts.1.2, h.count.1, h.count.2,
      cmp_dup, eq, mask]
  exact ⟨t, .block rfl,
    ⟨h.toCore.same rfl rfl rfl rfl rfl rfl rfl rfl, h.doneBytes, h.col,
      ⟨⟨h.consts.1.1,h.consts.1.2⟩, ⟨h.consts.2.1,h.consts.2.2⟩⟩⟩,
    h.num, h.ptr, ⟨h.count.1,h.count.2⟩, m, h.acc.a, h.acc.b, h.acc.c, h.acc.d, h.acc.e⟩

def chunkReg : Fin 4 → XReg
  | ⟨0,_⟩ => .xmm0
  | ⟨1,_⟩ => .xmm1
  | ⟨2,_⟩ => .xmm2
  | ⟨3,_⟩ => .xmm3

theorem chunk_run (hr : r < p.h) (hj : n + length wide ≤ p.w)
    (k : Fin 4) :
    Runs (accumulate (chunkReg k)
      (32*k.val : Nat)) (Scanning p wide n r k.val) (Scanning p wide n r (k.val+1)) := by
  have hl : 16 ≤ length wide := by cases wide <;> decide
  refine ⟨[.addr (p.ptr r (8*n+32*k.val))], fun o s h => ?_⟩
  have bound : 8*n+32*k.val+32 ≤ 8*p.w := by omega
  match k with
  | ⟨0, _⟩ =>
    exact ⟨_, mix_run h.toCore hr h.ptr .xmm0 (by decide) 0 bound,
      ⟨h.toCore.same rfl rfl rfl rfl rfl rfl rfl rfl, h.doneBytes, h.col,
        ⟨⟨h.consts.1.1,h.consts.1.2⟩, ⟨h.consts.2.1,h.consts.2.2⟩⟩⟩,
      h.num, h.ptr, ⟨h.count.1,h.count.2⟩, ⟨h.bits.1,h.bits.2⟩,
      mix_hit (x := .xmm0) (p := p) (c := 8*n+0) h.bits h.a, h.b, h.c, h.d, h.e⟩
  | ⟨1, _⟩ =>
    exact ⟨_, mix_run h.toCore hr h.ptr .xmm1 (by decide) 32 bound,
      ⟨h.toCore.same rfl rfl rfl rfl rfl rfl rfl rfl, h.doneBytes, h.col,
        ⟨⟨h.consts.1.1,h.consts.1.2⟩, ⟨h.consts.2.1,h.consts.2.2⟩⟩⟩,
      h.num, h.ptr, ⟨h.count.1,h.count.2⟩, ⟨h.bits.1,h.bits.2⟩,
      h.a, mix_hit (x := .xmm1) (p := p) (c := 8*n+32) h.bits h.b, h.c, h.d, h.e⟩
  | ⟨2, _⟩ =>
    exact ⟨_, mix_run h.toCore hr h.ptr .xmm2 (by decide) 64 bound,
      ⟨h.toCore.same rfl rfl rfl rfl rfl rfl rfl rfl, h.doneBytes, h.col,
        ⟨⟨h.consts.1.1,h.consts.1.2⟩, ⟨h.consts.2.1,h.consts.2.2⟩⟩⟩,
      h.num, h.ptr, ⟨h.count.1,h.count.2⟩, ⟨h.bits.1,h.bits.2⟩,
      h.a, h.b, mix_hit (x := .xmm2) (p := p) (c := 8*n+64) h.bits h.c, h.d, h.e⟩
  | ⟨3, _⟩ =>
    exact ⟨_, mix_run h.toCore hr h.ptr .xmm3 (by decide) 96 bound,
      ⟨h.toCore.same rfl rfl rfl rfl rfl rfl rfl rfl, h.doneBytes, h.col,
        ⟨⟨h.consts.1.1,h.consts.1.2⟩, ⟨h.consts.2.1,h.consts.2.2⟩⟩⟩,
      h.num, h.ptr, ⟨h.count.1,h.count.2⟩, ⟨h.bits.1,h.bits.2⟩,
      h.a, h.b, h.c, mix_hit (x := .xmm3) (p := p) (c := 8*n+96) h.bits h.d, h.e⟩

theorem finish_row (hr : r < p.h) (hj : n + length wide ≤ p.w) :
    Runs (.seq (if wide then accumulate .xmm9 128 .l128 else .block [])
      (.block [advance, .inc .r10, .vg (.vop (.vbin .vpaddq .l256 .xmm5 .xmm5 .xmm8))]))
      (Scanning p wide n r 4) (VecInv p wide n (r+1)) := by
  refine ⟨if wide then [.addr (p.ptr r (8*n+128))] else [], fun o s h => ?_⟩
  have endStep : ∀ u, Group p wide n o u → u.vg.gpr .r10 = bv r → u.vg.gpr .r11 = p.ptr r (8*n) →
      Both u .xmm5 (dup (bv r)) → Vectors p wide n (r+1) o u →
      ∃ v, Exec isa (.block [advance, .inc .r10, .vg (.vop (.vbin .vpaddq .l256 .xmm5 .xmm5 .xmm8))])
        u [] v ∧ VecInv p wide n (r+1) o v := by
    intro u hu hn hp hc hv
    apply block
    · rfl
    refine ⟨⟨hu.toCore.same rfl rfl rfl rfl rfl rfl rfl rfl, hu.doneBytes, hu.col,
      ⟨⟨hu.consts.1.1, hu.consts.1.2⟩, ⟨hu.consts.2.1, hu.consts.2.2⟩⟩⟩, ?_, ?_, ?_,
      ⟨hv.a, hv.b, hv.c, hv.d, hv.e⟩⟩
    · change u.vg.gpr .r10 + 1 = _
      rw [hn, bv, BitVec.ofNat_add]; rfl
    · change u.vg.gpr .r11 + u.vg.gpr .rcx * 8 + 0#64 = _
      rw [hp, hu.w, BitVec.add_zero]; exact succ_ptr _ _ _
    · change XBinOp.paddq.eval (u.vg.xmm .xmm5) (u.vg.xmm .xmm8) = dup (bv (r+1)) ∧
        XBinOp.paddq.eval (u.vg.ymmHi .xmm5) (u.vg.ymmHi .xmm8) = dup (bv (r+1))
      rw [hc.1, hc.2, hu.consts.2.1, hu.consts.2.2, add_dup]; exact ⟨rfl, rfl⟩
  cases wide
  · obtain ⟨u, eu, hu⟩ := endStep s h.toGroup h.num h.ptr h.count ⟨h.a,h.b,h.c,h.d,by simp⟩
    exact ⟨_, .seq (show Exec isa (.block []) s [] s from .block rfl) eu, hu⟩
  · have ee := mix2_run h.toCore hr h.ptr (by change n + 18 ≤ _ at hj; omega)
    obtain ⟨u, eu, hu⟩ := endStep (mix2 s (o.vg.mem.readW (p.ptr r (8*n+128)) 128))
      ⟨h.toCore.same rfl rfl rfl rfl rfl rfl rfl rfl, h.doneBytes, h.col,
        ⟨⟨h.consts.1.1, h.consts.1.2⟩, ⟨h.consts.2.1, h.consts.2.2⟩⟩⟩
      h.num h.ptr ⟨h.count.1, h.count.2⟩
      ⟨h.a,h.b,h.c,h.d,fun _ => mix2_hit h.bits (p := p) (c := 8*n+128) (h.e rfl)⟩
    exact ⟨_, .seq ee eu, hu⟩

theorem vector_step (hj : n + length wide ≤ p.w) (hr : r < p.h) :
    Runs (vector wide) (VecInv p wide n r) (VecInv p wide n (r+1)) :=
  (compare_run hr).seq <| (chunk_run hr hj 0).seq <| (chunk_run hr hj 1).seq <|
    (chunk_run hr hj 2).seq <| (chunk_run hr hj 3).seq <| finish_row hr hj

variable {j : Nat}


structure Writing (p : Public) (wide : Bool) (j d : Nat) (o s : S) : Prop where
  group : Group p wide j o s
  acc : Vectors p wide j p.h o s
  base : s.vg.gpr .rax = p.z
  doneBytes : Prefix p o (8*j+d) s.vg.mem

theorem output_ptr {d : Nat} (h : Writing p wide j d o s) (hj : wide = true → j = 0) :
    s.vg.ea (output wide d) = p.dst (8*j+d) := by
  cases wide
  · simp only [VG.X86_64.State.ea, output, indexed, Bool.false_eq_true, ↓reduceIte,
      h.base, h.group.col rfl, Public.dst, bv, BitVec.ofNat_add, BitVec.add_assoc,
      Nat.mul_comm 8 j, BitVec.ofNat_mul]
    rfl
  · simp [VG.X86_64.State.ea, output, h.base, hj rfl, Public.dst, bv]

theorem write_vec (hj : wide = true → j = 0) (d : Nat) (hd : 8*j+d+32 ≤ 8*p.w) (x : XReg)
    (get : ∀ o s, Vectors p wide j p.h o s → s.vg.ymm x = held p o p.h (8*j+d) 256) :
    Runs (.block [.vg (.vmovdquStore .l256 (output wide d) x)])
      (Writing p wide j d) (Writing p wide j (d+32)) := by
  refine ⟨[.addr (p.dst (8*j+d))], fun o s h => ?_⟩
  have k := h.group.toCore
  have e := output_ptr h hj
  have v := get o s h.acc
  have hm := k.store (held p o p.h (8*j+d) 256) hd
  have := k.entry.width
  apply block
  · simp only [execBlock, isa, Rind.X86_64.exec, VG.X86_64.exec, VG.X86_64.State.store256,
      e, v, k.write hd, ↓reduceIte, Option.map_some, Rind.X86_64.addrs, VG.X86_64.addrs]
    <;> rfl
  refine ⟨⟨hm, ?_, h.group.col, h.group.consts⟩, ⟨h.acc.a, h.acc.b, h.acc.c, h.acc.d, h.acc.e⟩,
    h.base, ?_⟩
  · intro i hi
    exact h.doneBytes.before (held p o p.h (8*j+d) 256) (by omega) i (by omega)
  · rw [← Nat.add_assoc]
    exact h.doneBytes.extend 32 (by omega)

theorem save_base (p : Public) (wide : Bool) (j : Nat) :
    Runs (.block [savedOut]) (VecInv p wide j p.h) (Writing p wide j 0) := by
  refine ⟨[.addr (p.sp+8#64)], fun o s h => ?_⟩
  apply block
  · simp [execBlock, isa, savedOut, Rind.X86_64.exec, Rind.X86_64.addrs, VG.X86_64.exec,
      VG.X86_64.addrs, readSrc, srcAddrs, VG.X86_64.State.load64, VG.X86_64.State.ea,
      h.sp, h.toCore.slots.2, h.out]
    <;> rfl
  exact ⟨⟨h.toCore.same rfl rfl rfl rfl rfl rfl rfl rfl, h.doneBytes, h.col,
    ⟨⟨h.consts.1.1, h.consts.1.2⟩, ⟨h.consts.2.1, h.consts.2.2⟩⟩⟩,
    ⟨h.acc.a, h.acc.b, h.acc.c, h.acc.d, h.acc.e⟩, rfl, h.doneBytes⟩

theorem store_runs (hj : wide = true → j = 0) (hw : j + length wide ≤ p.w) :
    Runs (stores wide) (VecInv p wide j p.h) (Group p wide (j+length wide)) := by
  have hl : 16 ≤ length wide := by cases wide <;> decide
  apply (save_base p wide j).seq
  apply (write_vec hj 0 (by omega) .xmm0 (fun _ _ h => h.a)).seq
  apply (write_vec hj 32 (by omega) .xmm1 (fun _ _ h => h.b)).seq
  apply (write_vec hj 64 (by omega) .xmm2 (fun _ _ h => h.c)).seq
  apply (write_vec hj 96 (by omega) .xmm3 (fun _ _ h => h.d)).seq
  cases wide
  · refine ⟨[], fun o s h => ?_⟩
    apply block
    · rfl
    refine ⟨h.group.toCore.same rfl rfl rfl rfl rfl rfl rfl rfl, ?_, fun _ => ?_,
      ⟨⟨h.group.consts.1.1, h.group.consts.1.2⟩, ⟨h.group.consts.2.1, h.group.consts.2.2⟩⟩⟩
    · rw [Nat.mul_add]; exact h.doneBytes
    · change s.vg.gpr .r9 + 16 = _
      rw [h.group.col rfl, bv, BitVec.ofNat_add]; rfl
  · refine ⟨[.addr (p.dst (8*j+128))], fun o s h => ?_⟩
    have k := h.group.toCore
    have e := output_ptr h hj
    change s.vg.ea (output true 128) = p.dst (8*j+128) at e
    have v := h.acc.e rfl
    change j+18 ≤ p.w at hw
    have hd : 8*j+128+16 ≤ 8*p.w := by omega
    have := k.entry.width
    apply block
    · simp only [execBlock, isa, Rind.X86_64.exec, VG.X86_64.exec, VG.X86_64.State.store128,
        e, v, k.write hd, ↓reduceIte, Option.map_some, Rind.X86_64.addrs, VG.X86_64.addrs]
      <;> rfl
    refine ⟨k.store (held p o p.h (8*j+128) 128) hd, ?_, by simp, ⟨⟨h.group.consts.1.1, h.group.consts.1.2⟩,
      ⟨h.group.consts.2.1, h.group.consts.2.2⟩⟩⟩
    rw [Nat.mul_add]
    exact h.doneBytes.extend 16 (by omega)

theorem vectors_run (hj : wide = true → j = 0) (hw : j + length wide ≤ p.w) :
    Runs (.seq (rows (vector wide)) (stores wide)) (VecInv p wide j 0) (Group p wide (j+length wide)) := by
  apply Runs.seq _ (store_runs hj hw)
  refine rows_runs (VecInv p wide j) p _ (fun _ _ _ h => ⟨h.toCore, h.num⟩) ?_ (fun _ => vector_step hw)
  intro _ o s h a b c d
  exact ⟨⟨h.toCore.same rfl rfl rfl rfl rfl rfl rfl rfl, h.doneBytes, h.col,
    ⟨⟨h.consts.1.1, h.consts.1.2⟩, ⟨h.consts.2.1, h.consts.2.2⟩⟩⟩,
    h.num, h.ptr, ⟨h.count.1,h.count.2⟩, ⟨h.acc.a,h.acc.b,h.acc.c,h.acc.d,h.acc.e⟩⟩

theorem reassoc {a b c : Prog isa} (h : Runs (.seq (.seq a b) c) A B) :
    Runs (.seq a (.seq b c)) A B := by
  obtain ⟨tr, go⟩ := h
  refine ⟨tr, fun o s hs => ?_⟩
  obtain ⟨u, e, hu⟩ := go o s hs
  cases e with
  | seq f g => cases f with
    | seq f₁ f₂ => exact ⟨_, by rw [List.append_assoc]; exact .seq f₁ (.seq f₂ g), hu⟩

theorem setup_run (h : Core p o s) : ∃ u, Exec isa setup s [.addr p.sp] u ∧ Core p o u ∧
    Consts o u ∧ u.vg.mem = s.vg.mem ∧ u.vg.xmm .xmm9 = s.vg.xmm .xmm9 ∧
    ∀ x : XReg, x ≠ .xmm4 → x ≠ .xmm8 → u.vg.ymm x = s.vg.ymm x := by
  apply block
  · simp [setup, execBlock, isa, Rind.X86_64.exec, Rind.X86_64.addrs, VG.X86_64.exec,
      VG.X86_64.addrs, readSrc, srcAddrs, VG.X86_64.State.ea, VG.X86_64.State.load64,
      VG.X86_64.State.setReg, VOp.exec, VG.X86_64.State.setV, h.sp, h.slots.1, h.sel]
    <;> rfl
  refine ⟨h.same rfl rfl rfl rfl rfl rfl rfl rfl, ?_, rfl, rfl, ?_⟩
  · simp [Consts, Both, VG.X86_64.State.setV, qword, dup]
    exact congrArg (fun x : Addr => x ++ x) (BitVec.extractLsb'_append_eq_right (a := 0#64))
  · intro x x4 x8
    simp [VG.X86_64.State.ymm, VG.X86_64.State.setV, x4, x8]

theorem zero_run (s : S) (wide : Bool) : ∃ t, Exec isa (zeros wide) s [] t ∧
    t.vg.gpr = s.vg.gpr ∧ t.vg.mem = s.vg.mem ∧ t.vg.rd = s.vg.rd ∧ t.vg.wr = s.vg.wr ∧
    (∀ o, Consts o s → Consts o t) ∧ ∀ p j o, Vectors p wide j 0 o t := by
  cases wide <;> apply block
  all_goals first | rfl | refine ⟨rfl, rfl, rfl, rfl, fun _ h => ⟨⟨h.1.1,h.1.2⟩, ⟨h.2.1,h.2.2⟩⟩, ?_⟩
  all_goals
    intro p j o
    constructor <;> simp [VG.X86_64.State.ymm, VG.X86_64.State.setV, VOp.exec,
      VBinOp.sse, VG.X86_64.State.lane, XBinOp.eval, held] <;> rfl

def Prepared (p : Public) (wide : Bool) (j : Nat) : P :=
  fun o s => Group p wide j o s ∧ Vectors p wide j 0 o s

def beginRows (wide : Bool) : Prog isa :=
  if wide then .block [.vg (.alu .xor .r10 (.reg .r10)), .vg (.mov .r11 (.reg .rsi))]
  else startRow

theorem begin_run (hj : wide = true → j = 0) :
    Runs (.seq counter (beginRows wide)) (Prepared p wide j) (VecInv p wide j 0) := by
  refine ⟨[], ?_⟩
  rintro o s ⟨h, v⟩
  have f : ∃ t, Exec isa counter s [] t ∧ Prepared p wide j o t ∧ Both t .xmm5 (dup 0) := by
    apply block
    · rfl
    refine ⟨⟨⟨h.toCore.same rfl rfl rfl rfl rfl rfl rfl rfl, h.doneBytes, h.col,
      ⟨⟨h.consts.1.1,h.consts.1.2⟩,⟨h.consts.2.1,h.consts.2.2⟩⟩⟩, ⟨v.a,v.b,v.c,v.d,v.e⟩⟩, ?_⟩
    simp [Both, VOp.exec, VG.X86_64.State.setV, VG.X86_64.State.setReg, dup, qword]
  obtain ⟨t, et, ⟨ht, vt⟩, ct⟩ := f
  have g : ∃ u, Exec isa (beginRows wide) t [] u ∧ VecInv p wide j 0 o u := by
    cases wide <;> apply block
    all_goals first | rfl | refine ⟨⟨ht.toCore.same rfl rfl rfl rfl rfl rfl rfl rfl, ht.doneBytes,
      ht.col, ⟨⟨ht.consts.1.1,ht.consts.1.2⟩,⟨ht.consts.2.1,ht.consts.2.2⟩⟩⟩, ?_, ?_,
      ⟨ct.1,ct.2⟩, ⟨vt.a,vt.b,vt.c,vt.d,vt.e⟩⟩
    all_goals simp [arithFlags, VG.X86_64.State.setReg, VG.X86_64.State.setFlags,
      VG.X86_64.State.ea, indexed, ht.table, bv]
    · rw [ht.col rfl]; exact start_eq p j
    · simp [hj rfl, Public.ptr, bv]
  obtain ⟨u, eu, hu⟩ := g
  exact ⟨_, .seq et eu, hu⟩

theorem clear_group (p : Public) (j : Nat) :
    Runs (zeros false) (Group p false j) (Prepared p false j) := by
  refine ⟨[], fun o s h => ?_⟩
  obtain ⟨t, e, regs, mem, rd, wr, k, v⟩ := zero_run s false
  exact ⟨_, e, ⟨h.toCore.same (by simp [saved, regs]) (by rw [regs]) (by rw [regs])
    (by rw [regs]) (by rw [regs]) rd wr mem, by rw [mem]; exact h.doneBytes,
    fun _ => by rw [regs, h.col rfl], k _ h.consts⟩, v p j o⟩

theorem block_run (h : j+16 ≤ p.w) :
    Runs block16 (Group p false j) (Group p false (j+16)) :=
  (clear_group p j).seq (reassoc ((begin_run (by simp : false = true → j = 0)).seq
    (vectors_run (by simp) h)))

theorem wide_run (hw : p.w = 18) : Runs width18 (Core p) (Done p) := by
  have init : Runs (.seq (zeros true) setup) (Core p) (Prepared p true 0) := by
    refine ⟨[.addr p.sp], fun o s h => ?_⟩
    obtain ⟨t, e, regs, mem, rd, wr, -, v⟩ := zero_run s true
    have ht : Core p o t := h.same (by simp [saved, regs]) (by rw [regs]) (by rw [regs])
      (by rw [regs]) (by rw [regs]) rd wr mem
    obtain ⟨u, f, hu, k, -, x9, same⟩ := setup_run ht
    specialize v p 0 o
    refine ⟨_, .seq e f, ⟨hu, by intro i hi; omega, by simp, k⟩, ?_⟩
    exact ⟨(same _ (by decide) (by decide)).trans v.a, (same _ (by decide) (by decide)).trans v.b,
      (same _ (by decide) (by decide)).trans v.c, (same _ (by decide) (by decide)).trans v.d,
      fun _ => x9.trans (v.e rfl)⟩
  have go := reassoc (init.seq (reassoc ((begin_run (wide := true) (j := 0) (by simp)).seq
    (vectors_run (by simp) (by rw [hw]; decide)))))
  exact go.post fun _ _ h => ⟨h.toCore, by rw [hw]; exact h.doneBytes⟩

theorem blocks_run (p : Public) : Runs blocks (Group p false 0) (Group p false (16*(p.w/16))) := by
  apply scan_runs (fun j => Group p false (16*j)) (p.w/16)
  · intro j hj
    refine ⟨[], fun o s h => ?_⟩
    have := h.entry.width
    have l : 16*j ≤ p.w := by omega
    have e : (bv p.w - bv (16*j)).toNat = p.w - 16*j := by
      rw [BitVec.toNat_sub_of_le] <;>
        simp [BitVec.le_def, bv, Nat.mod_eq_of_lt (show p.w < 2^64 by omega),
          Nat.mod_eq_of_lt (show 16*j < 2^64 by omega), l]
    have lt : p.w - 16*j < 16 ↔ ¬j < p.w/16 := by omega
    apply block
    · rfl
    refine ⟨⟨h.toCore.same rfl rfl rfl rfl rfl rfl rfl rfl, h.doneBytes, h.col,
      ⟨⟨h.consts.1.1,h.consts.1.2⟩,⟨h.consts.2.1,h.consts.2.2⟩⟩⟩, ?_, ?_⟩ <;>
      simp [VG.X86_64.eval, arithFlags, VG.X86_64.State.setFlags, VG.X86_64.State.setReg,
        h.w, h.col rfl, e, lt] <;> apply Bool.eq_iff_iff.mpr <;> simp
  · intro j hj
    rw [Nat.mul_succ]; exact block_run (by omega)

theorem generic_run (p : Public) : Runs generic (Core p) (Done p) := by
  have init : Runs (.seq setup (.block [.vg (.alu .xor .r9 (.reg .r9))])) (Core p) (Group p false 0) := by
    refine ⟨[.addr p.sp], fun o s h => ?_⟩
    obtain ⟨t, e, ht, k, -⟩ := setup_run h
    have first : ∃ u, Exec isa (.block [.vg (.alu .xor .r9 (.reg .r9))]) t [] u ∧ Group p false 0 o u := by
      apply block
      · rfl
      refine ⟨ht.same rfl rfl rfl rfl rfl rfl rfl rfl, by intro i hi; omega, fun _ => ?_,
        ⟨⟨k.1.1,k.1.2⟩,⟨k.2.1,k.2.2⟩⟩⟩
      change t.vg.gpr .r9 ^^^ t.vg.gpr .r9 = _
      simp [bv]
    obtain ⟨u, f, hu⟩ := first
    exact ⟨_, .seq e f, hu⟩
  exact ((reassoc (init.seq (blocks_run p))).post (C := Column p (16*(p.w/16)))
    (fun _ _ h => ⟨h.toCore,h.doneBytes,h.col rfl⟩)).seq (tail_runs (by omega))

theorem run (p : Public) : Runs prog (fun o s => Entry p o ∧ s = o) (Result p) := by
  apply (enter_runs p).seq
  apply Runs.seq _ (leave_runs p)
  by_cases hw : p.w = 18
  · obtain ⟨tr, go⟩ := wide_run hw
    refine ⟨.branch true :: tr, ?_⟩
    rintro o s ⟨h, e⟩
    obtain ⟨u, eu, hu⟩ := go o s h
    simp [hw] at e
    exact ⟨_, .iteT e eu, hu⟩
  · obtain ⟨tr, go⟩ := generic_run p
    refine ⟨.branch false :: tr, ?_⟩
    rintro o s ⟨h, e⟩
    obtain ⟨u, eu, hu⟩ := go o s h
    simp [hw] at e
    exact ⟨_, .iteF e eu, hu⟩

theorem correct (h : Entry p o) : ∃ tr u, Exec isa prog o tr u ∧ Result p o u := by
  obtain ⟨tr, go⟩ := run p
  exact ⟨tr, go o o ⟨h,rfl⟩⟩

theorem constantTime : ConstantTime isa (fun s => ∃ p, Entry p s)
    (fun s t => ∃ p, Entry p s ∧ Entry p t) prog := by
  rintro s t _ _ _ _ _ _ ⟨p, hs, ht⟩ es et
  obtain ⟨tr, go⟩ := run p
  obtain ⟨_, fs, _⟩ := go s s ⟨hs,rfl⟩
  obtain ⟨_, ft, _⟩ := go t t ⟨ht,rfl⟩
  exact (rind.asm.exec_det es fs).1.trans (rind.asm.exec_det et ft).1.symm

end Rind.X86_64.CopyRow
