module
public import Rind.Aarch64.Asm
public import Rind.Aarch64.RegisterFrame
public import RindIsa.AArch64.Compare
@[expose] public section

/-! The two inline comparisons in `low::aarch64::cpu`. The byte loop
reads exactly the shorter prefix, even for overlapping slices. Its
trace theorem needs no assumption about the accumulator. -/

open VG VG.AArch64 Rind.AArch64.Compare rind.aarch64.asm
namespace rind.aarch64.compare

def witness : S where
  vg := { gpr := fun _ => 0, sp := 0, mem := fun _ => 0, rd := [⟨0, 0⟩, ⟨0, 0⟩], wr := [] }
  x29 := 0

structure FixedPre (_ : S) : Prop

structure FixedPost (s s' : S) : Prop where
  frame : registers.Frame s s' [] [.x0, .x1]
  equal : (s'.vg.gpr .x0).toNat = 0 ↔
    (s.vg.gpr .x0).toNat = (s.vg.gpr .x2).toNat ∧ (s.vg.gpr .x1).toNat = (s.vg.gpr .x3).toNat

theorem run_block {is : List Ins} {s u : S} {t : List Leak} {P : S → Prop}
    (e : execBlock I is s = some (u, t)) (post : P u) :
    ∃ u, Exec I (.block is) s t u ∧ P u := ⟨_, .block e, post⟩

theorem nat_zero {w : Nat} (x : BitVec w) : x.toNat = 0 ↔ x = 0#w :=
  (BitVec.toNat_eq (x := x) (y := 0#w)).symm

theorem fixed_run (s : S) : ∃ s', Exec I fixed s [] s' ∧ FixedPost s s' := by
  unfold fixed
  apply run_block
  · rw [execBlock_acc]
    a64_run [BitVec.setWidth_eq]
    rfl
  · refine ⟨⟨fun _ _ => rfl, fun r hr => ?_, rfl, rfl⟩, ?_⟩
    · simp at hr
      simp [hr]
    · simp only [gpr_write, ↓reduceIte, nat_zero, BitVec.or_eq_zero_iff,
        BitVec.xor_eq_zero_iff, ← BitVec.toNat_eq]

/-- Register-only equality preserves flags and has an empty trace. -/
theorem ct_compare_16_correct :
    (∀ s, FixedPre s → ∃ t s', Exec I fixed s t s' ∧ FixedPost s s') ∧
      ConstantTime I FixedPre (fun _ _ => True) fixed ∧ ∃ s, FixedPre s := by
  refine ⟨fun s _ => ⟨[], fixed_run s⟩, ?_, witness, ⟨⟩⟩
  intro s₁ s₂ _ _ _ _ _ _ _ x₁ x₂
  obtain ⟨_, y₁, _⟩ := fixed_run s₁
  obtain ⟨_, y₂, _⟩ := fixed_run s₂
  exact (exec_det x₁ y₁).1.trans (exec_det x₂ y₂).1.symm

def count (s : S) := (s.vg.gpr .x2).toNat

def prefixAt (s : S) (r : Reg) (n : Nat) : List Byte :=
  (List.range n).map fun i => s.vg.mem (s.vg.gpr r + BitVec.ofNat 64 i)

def reads (s : S) (j : Nat) : List Leak :=
  [.addr (s.vg.gpr .x0 + BitVec.ofNat 64 j), .addr (s.vg.gpr .x1 + BitVec.ofNat 64 j)]

def trace (s : S) : List Leak :=
  match count s with
  | 0 => [.branch true]
  | m + 1 => .branch false :: loopTrace (reads s) 1 0 m

structure Bounds (s : S) : Prop where
  rd : s.vg.rd = [⟨s.vg.gpr .x0, count s⟩, ⟨s.vg.gpr .x1, count s⟩]
  wr : s.vg.wr = []

structure Pre (s : S) extends Bounds s where
  zero : s.vg.gpr .x3 = 0

def Pub (s t : S) : Prop :=
  s.vg.gpr .x0 = t.vg.gpr .x0 ∧ s.vg.gpr .x1 = t.vg.gpr .x1 ∧ s.vg.gpr .x2 = t.vg.gpr .x2

abbrev clobbers : List Reg := [.x0, .x1, .x2, .x3, .x4, .x5]

structure Post (s s' : S) : Prop where
  frame : Frame s s' [] clobbers
  mem : s'.vg.mem = s.vg.mem
  bound : (s'.vg.gpr .x3).toNat < 256
  equal : (s'.vg.gpr .x3).toNat % 256 = 0 ↔ prefixAt s .x0 (count s) = prefixAt s .x1 (count s)

def setFlags (s : S) (a b : BitVec 64) : S := { s with vg := s.vg.flagsAdd a b true }

def tested (s : S) : S := setFlags s (s.vg.gpr .x2) (~~~(0#64))

theorem test_run (s : S) : Exec I (.block [.cmpImm .x2 0]) s [] (tested s) := by
  exact .block rfl

theorem test_zf (s : S) : (tested s).vg.zf = decide (count s = 0) := by
  simp only [tested, setFlags, State.flagsAdd, count, BitVec.add_assoc]
  simp [nat_zero]

def combine (acc : BitVec 64) (a b : Byte) : BitVec 64 :=
  ((acc.setWidth 32) ||| ((a.setWidth 32) ^^^ (b.setWidth 32))).setWidth 64

theorem combine_byte (d a b : Byte) :
    combine (d.setWidth 64) a b = (d ||| (a ^^^ b)).setWidth 64 := by
  simp [combine, BitVec.setWidth_setWidth]

theorem step_run (s : S) (ha : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x0) 1)
    (hb : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x1) 1) :
    ∃ u, Exec I step s [.addr (s.vg.gpr .x0), .addr (s.vg.gpr .x1)] u ∧
      Frame s u [] clobbers ∧ u.vg.mem = s.vg.mem ∧
      u.vg.gpr .x0 = s.vg.gpr .x0 + 1 ∧ u.vg.gpr .x1 = s.vg.gpr .x1 + 1 ∧
      u.vg.gpr .x2 = s.vg.gpr .x2 - 1 ∧
      u.vg.gpr .x3 = combine (s.vg.gpr .x3) (s.vg.mem (s.vg.gpr .x0)) (s.vg.mem (s.vg.gpr .x1)) := by
  unfold step
  apply run_block
  · rw [execBlock_acc]
    a64_run [VG.AArch64.addr, BitVec.add_zero, BitVec.ofNat_eq_ofNat]
    rfl
  · unfold clobbers
    a64_out
    have byte (x : Byte) : (0#0 ++ x : BitVec 8) = x := by bv_decide
    simp [combine, State.read, Mem.read, Size.bits, byte, BitVec.setWidth_setWidth]

structure Inv (s : S) (j : Nat) (u : S) : Prop where
  frame : Frame s u [] clobbers
  mem : u.vg.mem = s.vg.mem
  a : u.vg.gpr .x0 = s.vg.gpr .x0 + BitVec.ofNat 64 j
  b : u.vg.gpr .x1 = s.vg.gpr .x1 + BitVec.ofNat 64 j
  remaining : count u = count s - j
  acc : s.vg.gpr .x3 = 0 → ∃ d : Byte, u.vg.gpr .x3 = d.setWidth 64 ∧
    (d = 0#8 ↔ prefixAt s .x0 j = prefixAt s .x1 j)

theorem flags_frame (s : S) (a b : BitVec 64) : Frame s (setFlags s a b) [] clobbers :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl⟩

theorem test_frame (s : S) : Frame s (tested s) [] clobbers :=
  flags_frame s _ _

theorem test_gpr (s : S) : (tested s).vg.gpr = s.vg.gpr :=
  gpr_flagsAdd _ _ _ _

theorem test_mem (s : S) : (tested s).vg.mem = s.vg.mem :=
  mem_flagsAdd _ _ _ _

theorem init (s : S) : Inv s 0 (tested s) := by
  refine ⟨test_frame s, test_mem s, ?_, ?_, ?_, ?_⟩
  · simp [test_gpr]
  · simp [test_gpr]
  · simp [count, test_gpr]
  · intro h
    exact ⟨0#8, by simp [test_gpr, h], by simp [prefixAt]⟩

theorem finish {s u : S} (h : Inv s (count s) u) (hz : s.vg.gpr .x3 = 0) : Post s u := by
  obtain ⟨d, hd, he⟩ := h.acc hz
  refine ⟨h.frame, h.mem, ?_, ?_⟩
  · rw [hd, BitVec.toNat_setWidth_of_le (by decide)]
    exact d.isLt
  · rw [hd, BitVec.toNat_setWidth_of_le (by decide), ← he]
    rw [Nat.mod_eq_of_lt (show d.toNat < 256 from d.isLt)]
    exact nat_zero d

theorem iteration (s : S) (h : Bounds s) (j : Nat) (u : S) (inv : Inv s j u) (hj : j < count s) :
    ∃ v, Exec I (.seq step (.block [.cmpImm .x2 0])) u (reads s j) v ∧
      I.eval (.flags .ne) v = some (decide (j + 1 < count s)) ∧ Inv s (j + 1) v := by
  have ha : InRegions (u.vg.rd ++ u.vg.wr) (u.vg.gpr .x0) 1 := by
    rw [inv.a, inv.frame.rd, inv.frame.wr, h.rd, h.wr, List.append_nil]
    apply InRegions.sub (n := count s) _ _ _ hj
    exact ⟨_, List.mem_cons_self, by simp [Region.Contains]⟩
  have hb : InRegions (u.vg.rd ++ u.vg.wr) (u.vg.gpr .x1) 1 := by
    rw [inv.b, inv.frame.rd, inv.frame.wr, h.rd, h.wr, List.append_nil]
    apply InRegions.sub (n := count s) _ _ _ hj
    exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp [Region.Contains]⟩
  obtain ⟨v, ev, frame, mem, a, b, c, acc⟩ := step_run u ha hb
  have left : count v = count s - (j + 1) := by
    have rem := inv.remaining
    have one : (1 : BitVec 64) ≤ u.vg.gpr .x2 := by
      change 1 ≤ count u
      omega
    unfold count at rem ⊢
    rw [c, BitVec.toNat_sub_of_le one, rem, Nat.sub_sub]
    rfl
  refine ⟨tested v, ?_, ?_, ⟨(inv.frame.trans frame).trans (test_frame v),
    (test_mem v).trans (mem.trans inv.mem), ?_, ?_, ?_, ?_⟩⟩
  · simpa only [reads, inv.a, inv.b, List.append_nil] using Exec.seq ev (test_run v)
  · change some (!(tested v).vg.zf) = _
    rw [test_zf, left]
    by_cases hn : j + 1 < count s
    · simp [hn, Nat.ne_of_gt (Nat.sub_pos_of_lt hn)]
    · simp [hn, Nat.sub_eq_zero_of_le (Nat.le_of_not_lt hn)]
  · simp only [test_gpr]
    rw [a, inv.a, BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  · simp only [test_gpr]
    rw [b, inv.b, BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  · simpa only [count, test_gpr] using left
  · intro hz
    obtain ⟨d, hd, he⟩ := inv.acc hz
    rw [hd, combine_byte, inv.mem, inv.a, inv.b] at acc
    simp only [test_gpr]
    refine ⟨_, acc, ?_⟩
    rw [BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, he]
    simp only [prefixAt, List.range_succ, List.map_append, List.map_singleton]
    simp

/-- Exact trace and final invariant, even with a nonzero initial x3. -/
theorem run (s : S) (h : Bounds s) : ∃ u, Exec I bytes s (trace s) u ∧ Inv s (count s) u := by
  unfold bytes trace
  cases hn : count s with
  | zero =>
    refine ⟨tested s, Exec.seq (test_run s) (.iteT ?_ (.block rfl)), init s⟩
    change some (tested s).vg.zf = _
    simp [test_zf, hn]
  | succ m =>
    obtain ⟨u, e, inv⟩ := loop_ok (Inv s) (· < count s) (fun j => decide (j + 1 < count s))
      (reads s) 1 (iteration s h) m 0 (tested s) (init s)
      (by simpa only [hn, one_mul, zero_add] using fun (i : Nat) (hi : i ≤ m) => Nat.lt_succ_of_le hi)
      (by simp [hn]) (by simp [hn])
    refine ⟨u, Exec.seq (test_run s) (.iteF ?_ e), by simpa using inv⟩
    change some (tested s).vg.zf = _
    simp [test_zf, hn]

theorem safe : ConstantTime I Bounds Pub bytes := by
  intro s₁ s₂ _ _ _ _ h₁ h₂ ⟨a, b, c⟩ x₁ x₂
  obtain ⟨_, y₁, _⟩ := run s₁ h₁
  obtain ⟨_, y₂, _⟩ := run s₂ h₂
  rw [(exec_det x₁ y₁).1, (exec_det x₂ y₂).1]
  have r : reads s₁ = reads s₂ := by funext j; simp only [reads, a, b]
  simp only [trace, count, c, r]

/-- Comparison of two readable prefixes, returning the difference in one byte. -/
theorem ct_compare_bytes_correct :
    (∀ s, Pre s → ∃ t s', Exec I bytes s t s' ∧ Post s s') ∧
      ConstantTime I Pre Pub bytes ∧ ∃ s, Pre s := by
  refine ⟨?_, fun _ _ _ _ _ _ h₁ h₂ => safe _ _ _ _ _ _ h₁.toBounds h₂.toBounds,
    witness, ⟨⟨rfl, rfl⟩, rfl⟩⟩
  intro s h
  obtain ⟨u, e, inv⟩ := run s h.toBounds
  exact ⟨_, _, e, finish inv h.zero⟩

end rind.aarch64.compare
