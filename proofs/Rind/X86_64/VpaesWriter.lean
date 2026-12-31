module
public import Rind.X86_64.VpaesCall
@[expose] public section

/-!
# Memory invariant of the vpaes schedule writer

Index i always counts forward through FIPS 197, even when RDX walks
backwards. Only the key array and the private helpers' return slot can
change. This leaves the round count at offset 240 intact.
-/

namespace Rind.X86_64.Vpaes
open VG Rind.X86_64.Ssse3
open VG.X86_64 hiding byte ofBytes
open rind.vale

structure Writer where
  start : State
  stack : Stack
  out : Addr
  key : List (BitVec 32)
  dec : Bool

def Writer.array (w : Writer) : Region := ⟨w.out, 240⟩
def Writer.changes (w : Writer) := [w.stack.slot, w.array]
def Writer.index (w : Writer) (a : Algorithm) (i : Nat) := if w.dec then nr a - i else i
def Writer.addr (w : Writer) (a : Algorithm) (i : Nat) := w.out + shiftIndex (w.index a i)
def Writer.mask (w : Writer) (a : Algorithm) (i : Nat) :=
  if w.dec then (nr a - i) % 4 else opposite (i % 4)
def Writer.keys (w : Writer) (a : Algorithm) := if w.dec then decKey a w.key else encKey a w.key
def Writer.value (w : Writer) (a : Algorithm) (i : Nat) := w.keys a (w.index a i)

structure Writer.Layout (w : Writer) : Prop where
  stack : w.stack.Ready w.start
  writable : ∃ n, 240 ≤ n ∧ (⟨w.out, n⟩ : Region) ∈ w.stack.wr
  separate : w.array.Disjoint w.stack.slot
  tables : Tables w.start
  apart : ∀ r ∈ w.changes, Apart (w.start.vg.syms constsName) r

/-- All FIPS keys strictly before n have been written. -/
structure Written (w : Writer) (a : Algorithm) (n : Nat) (mem : VG.Mem) : Prop where
  frame : Frame w.changes w.start.vg.mem mem
  keys : ∀ i < n, mem.readW (w.addr a i) 128 = w.value a i

variable {w : Writer} {a : Algorithm} {i n : Nat} {s t : State} {mem mem' : VG.Mem}

theorem Writer.index_le (w : Writer) (h : i ≤ nr a) : w.index a i ≤ nr a := by
  unfold Writer.index
  split <;> omega

theorem Writer.inside (w : Writer) (h : i ≤ nr a) : w.array.Contains (w.addr a i) 16 := by
  have hn : nr a ≤ 14 := by cases a <;> decide
  have := w.index_le h
  unfold Region.Contains Writer.array Writer.addr shiftIndex
  rw [VG.Mem.sub_ofNat_toNat _ (by omega)]
  change 16 * _ + 16 ≤ 240
  omega

theorem Writer.Layout.write (l : w.Layout) (p : Stack) (hw : p.wr = w.stack.wr)
    (hs : p.At s) (hi : i ≤ nr a) : InRegions s.vg.wr (w.addr a i) 16 := by
  rw [hs.wr, Stack.writes, hw]
  obtain ⟨n, hn, hr⟩ := l.writable
  exact ⟨⟨w.out, n⟩, List.mem_cons_of_mem _ hr, le_trans (w.inside hi) hn⟩

theorem Writer.advance_addr (w : Writer) (hi : i < nr a) :
    advance (w.addr a i) w.dec = w.addr a (i+1) := by
  unfold advance Writer.addr Writer.index shiftIndex
  cases w.dec
  · simp only [Bool.false_eq_true, ite_false, Nat.mul_add, Nat.mul_one, BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  · simp only [ite_true, show nr a - i = nr a - (i+1) + 1 by omega, Nat.mul_add, Nat.mul_one,
      BitVec.ofNat_add, ← BitVec.add_assoc]
    exact BitVec.add_sub_cancel _ _

theorem Writer.mask_lt (w : Writer) (a : Algorithm) (i : Nat) : w.mask a i < 4 := by
  unfold Writer.mask opposite
  split <;> omega

theorem Writer.mask_next (w : Writer) (hi : i < nr a) :
    (w.mask a i + 3) % 4 = w.mask a (i+1) := by
  unfold Writer.mask opposite
  split <;> omega

theorem Writer.middle_value (w : Writer) (hi : 0 < i) (hn : i < nr a) :
    permute (w.mask a i) (middle w.dec (encode (roundKey a w.key i))) = w.value a i := by
  simp only [Writer.value, Writer.keys, Writer.index, Writer.mask, middle]
  cases w.dec
  · simp [encKey, Nat.ne_of_gt hi, Nat.ne_of_lt hn]
  · simp only [ite_true, decKey, ite_eq_right (show nr a - i ≠ 0 by omega),
      ite_eq_right (show nr a - i ≠ nr a by omega), show nr a - (nr a - i) = i by omega]

theorem Written.scratch (h : Written w a n mem) (l : w.Layout) (hn : n ≤ nr a + 1)
    (hf : Frame [w.stack.slot] mem mem') : Written w a n mem' := by
  refine ⟨h.frame.trans (hf.mono (by simp [Writer.changes])), ?_⟩
  intro i hi
  rw [hf.readW (w.inside (show i ≤ nr a by omega)) (by simpa using l.separate) (by decide), h.keys i hi]

theorem row_separate {j : Nat} (base : Addr) (hi : i < 2 ^ 59) (hj : j < 2 ^ 59) (he : i ≠ j) :
    VG.Mem.Sep (base + shiftIndex i) 16 (base + shiftIndex j) 16 := by
  intro x hx hy
  have e (k : Nat) (hk : k < 2 ^ 59) (h : (x - (base + shiftIndex k)).toNat < 16) :
      (x - base).toNat = (x - (base + shiftIndex k)).toNat + 16*k := by
    have heq : x - base = x - (base + shiftIndex k) + shiftIndex k := by bv_omega
    rw [heq, BitVec.toNat_add, show (shiftIndex k).toNat = 16*k from
      (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega)), Nat.mod_eq_of_lt (by omega)]
  have := e i hi hx
  have := e j hj hy
  omega

theorem Written.put (h : Written w a n mem) (hn : n ≤ nr a) :
    Written w a (n+1) (mem.writeW (w.addr a n) (w.value a n)) := by
  refine ⟨h.frame.writeW (by simp [Writer.changes] : w.array ∈ w.changes) _ (w.inside hn), ?_⟩
  intro i hi
  by_cases e : i = n
  · subst i
    exact VG.Mem.readW_writeW_self _ _ 16 _ (by decide)
  have hb : nr a ≤ 14 := by cases a <;> decide
  have hn' := w.index_le hn
  have hi' := w.index_le (show i ≤ nr a by omega)
  have hd : w.index a i ≠ w.index a n := by unfold Writer.index; split <;> omega
  rw [VG.Mem.readW_writeW_sep (row_separate w.out (by omega) (by omega) hd) (by decide)]
  exact h.keys _ (by omega)

/-- Live registers just after store i. XMM0, XMM6–8 and the counter
are tracked by each key-size loop. -/
structure Cursor (w : Writer) (a : Algorithm) (i : Nat) (s : State) : Prop where
  layout : w.Layout
  keep : saved s = saved w.start
  stack : w.stack.At s
  written : Written w a (i+1) s.vg.mem
  hot : Hot s
  ptr : s.vg.gpr .rdx = w.addr a i
  dir : s.vg.gpr .rcx = if w.dec then 1 else 0
  idx : s.vg.gpr .r8 = shiftIndex (w.mask a (i+1))
  base : s.vg.gpr .r10 = s.vg.syms constsName + 304

theorem Cursor.ready (h : Cursor w a i s) : w.stack.Ready s :=
  ⟨h.stack, show s.lo.toNat + 8 ≤ _ by
    rw [show s.lo = w.start.lo from congrArg (fun u => u.lo) h.keep]
    exact h.layout.stack.room⟩

theorem Cursor.tables (h : Cursor w a i s) : Tables s :=
  h.layout.tables.frame (congrArg (fun u => u.vg.rd) h.keep)
    (congrArg (fun u => u.vg.syms) h.keep) h.written.frame h.layout.apart

theorem Cursor.constants (h : Cursor w a i s) : Constants (w.stack.enter s) := by
  apply h.tables.push
  rw [show s.vg.syms = w.start.vg.syms from congrArg (fun u => u.vg.syms) h.keep]
  exact h.layout.apart _ List.mem_cons_self

theorem Cursor.call_mem (h : Cursor w a i s) (hi : i ≤ nr a) (he : t.vg.mem = (w.stack.enter s).vg.mem) :
    Written w a (i+1) (w.stack.leave t).vg.mem := by
  apply Written.scratch _ h.layout (by omega) (w.stack.pop_frame t)
  rw [he]
  exact h.written.scratch h.layout (by omega) (w.stack.push_frame s)

theorem store_middle (h : Cursor w a i s) (hi : i + 1 < nr a)
    (hv : s.vg.xmm .xmm0 = encode (roundKey a w.key (i+1))) :
    WP isa (call "vpaes_schedule_mangle" scheduleMangle) s fun t =>
      Cursor w a (i+1) t ∧ t.vg.gpr .rsi = s.vg.gpr .rsi ∧
      t.vg.xmm .xmm0 = s.vg.xmm .xmm0 ∧ t.vg.xmm .xmm6 = s.vg.xmm .xmm6 ∧
      t.vg.xmm .xmm7 = s.vg.xmm .xmm7 ∧ t.vg.xmm .xmm8 = s.vg.xmm .xmm8 := by
  let p := w.stack
  have ep : advance ((p.enter s).vg.gpr .rdx) w.dec = w.addr a (i+1) :=
    (congrArg (fun b => advance b w.dec) h.ptr).trans (w.advance_addr (by omega))
  refine invoke h.ready (mangle_spec _ w.dec _ (w.mask_lt a (i+1)) h.constants h.hot.mask
    h.idx h.base h.dir ?_) ?_
  · rw [ep]
    exact h.layout.write p.down rfl ⟨rfl, rfl⟩ hi.le
  rintro t ⟨b, c, r, rfl⟩
  have hm : Written w a (i+2) ((p.enter s).vg.mem.writeW (w.addr a (i+1)) (w.value a (i+1))) :=
    (h.written.scratch h.layout (by omega) (p.push_frame s)).put hi.le
  have he : permute (w.mask a (i+1)) (middle w.dec ((p.enter s).vg.xmm .xmm0)) = w.value a (i+1) :=
    (congrArg (fun v => permute _ (middle w.dec v)) hv).trans (w.middle_value (by omega) hi)
  refine ⟨⟨rfl, rfl⟩, ?_, ⟨h.layout, h.keep, ⟨rfl, rfl⟩, ?_, ?_, ep, h.dir, ?_, h.base⟩,
    rfl, rfl, rfl, rfl, rfl⟩
  · rw [VG.Mem.readW_writeW_sep]
    · rw [ep]
      exact h.layout.separate.symm.sep (Region.contains_self _ 8) (w.inside hi.le)
    · decide
  · apply Written.scratch _ h.layout (by omega) (p.pop_frame _)
    rw [ep, he]
    exact hm
  · exact ⟨h.hot.mask, h.hot.inv, h.hot.inva, h.hot.sbhi, h.hot.sblo⟩
  · exact congrArg shiftIndex (w.mask_next hi)

end Rind.X86_64.Vpaes
