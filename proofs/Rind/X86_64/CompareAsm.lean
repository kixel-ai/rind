module
public import Rind.X86_64.Asm
public import RindIsa.X86_64.Compare
@[expose] public section

/-! The two inline comparisons in `low::x86_64::cpu`. The byte loop
reads exactly the shorter prefix, even for overlapping slices. Its
trace theorem needs no assumption about the accumulator. -/

open VG VG.X86_64 Rind.X86_64.Compare rind.x86_64.asm
namespace rind.x86_64.compare

def witness : S where
  vg := {
    gpr := fun _ => 0, cf := none, of := none, zf := none, sf := none,
    mem := fun _ => 0, rd := [⟨0, 0⟩, ⟨0, 0⟩], wr := [] }
  lo := 0

-- The block can clobber arithmetic flags. Keep memory and opmasks in its frame.
structure CompareFrame (s s' : S) (gs : List Reg) : Prop extends Frame s s' gs where
  mem : s'.vg.mem = s.vg.mem
  k : s'.k = s.k

theorem CompareFrame.trans {s u v : S} {gs : List Reg}
    (a : CompareFrame s u gs) (b : CompareFrame u v gs) : CompareFrame s v gs :=
  ⟨a.toFrame.trans b.toFrame, b.mem.trans a.mem, b.k.trans a.k⟩

structure FixedPre (_ : S) : Prop

structure FixedPost (s s' : S) : Prop where
  frame : CompareFrame s s' [.rax, .rcx]
  equal : (s'.vg.gpr .rax).toNat = 0 ↔
    (s.vg.gpr .rax).toNat = (s.vg.gpr .rdx).toNat ∧ (s.vg.gpr .rcx).toNat = (s.vg.gpr .r8).toNat

theorem run_block {is : List Ins} {s u : S} {t : List Leak} {P : S → Prop}
    (e : execBlock I is s = some (u, t)) (post : P u) :
    ∃ u, Exec I (.block is) s t u ∧ P u := ⟨_, .block e, post⟩

theorem nat_zero {w : Nat} (x : BitVec w) : x.toNat = 0 ↔ x = 0#w :=
  (BitVec.toNat_eq (x := x) (y := 0#w)).symm

theorem fixed_run (s : S) : ∃ s', Exec I fixed s [] s' ∧ FixedPost s s' := by
  unfold fixed
  apply run_block
  · rw [execBlock_acc]
    simp only [execAcc_cons, execAcc_nil, Rind.X86_64.exec, Option.map_some,
      VG.X86_64.exec, execAlu, readSrc, Option.bind_some, Rind.X86_64.addrs,
      VG.X86_64.addrs, srcAddrs, List.map_nil, List.append_nil]
    rfl
  · refine ⟨⟨⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, ?_⟩
    · simp at hr
      simp [hr]
    · simp only [gpr_setReg, gpr_arithFlags, reduceCtorEq, ↓reduceIte, nat_zero,
        BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, ← BitVec.toNat_eq]

/-- Register-only equality has an empty trace. -/
theorem ct_compare_16_correct :
    (∀ s, FixedPre s → ∃ t s', Exec I fixed s t s' ∧ FixedPost s s') ∧
      ConstantTime I FixedPre (fun _ _ => True) fixed ∧ ∃ s, FixedPre s := by
  refine ⟨fun s _ => ⟨[], fixed_run s⟩, ?_, witness, ⟨⟩⟩
  intro s₁ s₂ _ _ _ _ _ _ _ x₁ x₂
  obtain ⟨_, y₁, _⟩ := fixed_run s₁
  obtain ⟨_, y₂, _⟩ := fixed_run s₂
  exact (exec_det x₁ y₁).1.trans (exec_det x₂ y₂).1.symm

def count (s : S) := (s.vg.gpr .rdx).toNat

def prefixAt (s : S) (r : Reg) (n : Nat) : List Byte :=
  (List.range n).map fun i => s.vg.mem (s.vg.gpr r + BitVec.ofNat 64 i)

def reads (s : S) (j : Nat) : List Leak :=
  [.addr (s.vg.gpr .rdi + BitVec.ofNat 64 j), .addr (s.vg.gpr .rsi + BitVec.ofNat 64 j)]

def trace (s : S) : List Leak :=
  match count s with
  | 0 => [.branch true]
  | m + 1 => .branch false :: loopTrace (reads s) 1 0 m

structure Bounds (s : S) : Prop where
  rd : s.vg.rd = [⟨s.vg.gpr .rdi, count s⟩, ⟨s.vg.gpr .rsi, count s⟩]
  wr : s.vg.wr = []

structure Pre (s : S) extends Bounds s where
  zero : s.vg.gpr .rax = 0

def Pub (s t : S) : Prop :=
  s.vg.gpr .rdi = t.vg.gpr .rdi ∧ s.vg.gpr .rsi = t.vg.gpr .rsi ∧ s.vg.gpr .rdx = t.vg.gpr .rdx

abbrev clobbers : List Reg := [.rdi, .rsi, .rdx, .rax, .rcx, .r8]

structure Post (s s' : S) : Prop where
  frame : CompareFrame s s' clobbers
  bound : (s'.vg.gpr .rax).toNat < 256
  equal : (s'.vg.gpr .rax).toNat % 256 = 0 ↔ prefixAt s .rdi (count s) = prefixAt s .rsi (count s)

def tested (s : S) : S := { s with vg := arithFlags s.vg (s.vg.gpr .rdx) false false }

theorem test_run (s : S) : Exec I (.block [.vg (.alu .cmp .rdx (.imm 0))]) s [] (tested s) := by
  apply Exec.block
  simp [execBlock, I, Rind.X86_64.exec, VG.X86_64.exec, execAlu, readSrc, Rind.X86_64.addrs,
    VG.X86_64.addrs, srcAddrs, tested, subOverflow]

theorem test_zf (s : S) : (tested s).vg.zf = some (decide (count s = 0)) := by
  simp only [tested, zf_arithFlags, count, nat_zero, Option.some.injEq]
  by_cases h : s.vg.gpr .rdx = 0#64 <;> simp [h]

def combine (acc : BitVec 64) (a b : Byte) : BitVec 64 :=
  ((acc.setWidth 32) ||| ((a.setWidth 32) ^^^ (b.setWidth 32))).setWidth 64

theorem combine_byte (d a b : Byte) :
    combine (d.setWidth 64) a b = (d ||| (a ^^^ b)).setWidth 64 := by
  simp [combine, BitVec.setWidth_setWidth]

private theorem ea_base (s : VG.X86_64.State) (r : Reg) :
    s.ea { base := r, disp := 0 } = s.gpr r := by
  unfold State.ea
  change s.gpr r + (0 : BitVec 64) = s.gpr r
  simp

theorem step_run (s : S) (ha : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rdi) 1)
    (hb : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rsi) 1) :
    ∃ u, Exec I step s [.addr (s.vg.gpr .rdi), .addr (s.vg.gpr .rsi)] u ∧
      CompareFrame s u clobbers ∧
      u.vg.gpr .rdi = s.vg.gpr .rdi + 1 ∧ u.vg.gpr .rsi = s.vg.gpr .rsi + 1 ∧
      u.vg.gpr .rdx = s.vg.gpr .rdx - 1 ∧
      u.vg.gpr .rax = combine (s.vg.gpr .rax) (s.vg.mem (s.vg.gpr .rdi)) (s.vg.mem (s.vg.gpr .rsi)) := by
  unfold step
  apply run_block
  · rw [execBlock_acc]
    simp only [execAcc_cons, execAcc_nil, Rind.X86_64.exec, Option.map_some,
      VG.X86_64.exec, execAlu, execAlu32, readSrc, readSrc32, Option.bind_some, Rind.X86_64.addrs,
      VG.X86_64.addrs, srcAddrs, ea_base, State.load8, ha, hb,
      gpr_arithFlags, State.setReg32,
      List.map_nil, List.map_cons, List.nil_append, List.append_nil, mem_setReg, gpr_setReg,
      rd_setReg, wr_setReg, reduceCtorEq, ↓reduceIte]
    rfl
  · refine ⟨⟨⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, ?_⟩
    · simp [clobbers] at hr
      simp [hr]
    · simp [combine, BitVec.setWidth_setWidth]

structure Inv (s : S) (j : Nat) (u : S) : Prop where
  frame : CompareFrame s u clobbers
  a : u.vg.gpr .rdi = s.vg.gpr .rdi + BitVec.ofNat 64 j
  b : u.vg.gpr .rsi = s.vg.gpr .rsi + BitVec.ofNat 64 j
  remaining : count u = count s - j
  acc : s.vg.gpr .rax = 0 → ∃ d : Byte, u.vg.gpr .rax = d.setWidth 64 ∧
    (d = 0#8 ↔ prefixAt s .rdi j = prefixAt s .rsi j)

theorem test_frame (s : S) : CompareFrame s (tested s) clobbers :=
  ⟨⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

theorem test_gpr (s : S) : (tested s).vg.gpr = s.vg.gpr := rfl

theorem init (s : S) : Inv s 0 (tested s) := by
  refine ⟨test_frame s, ?_, ?_, ?_, ?_⟩
  · simp [test_gpr]
  · simp [test_gpr]
  · simp [count, test_gpr]
  · intro h
    exact ⟨0#8, by simp [test_gpr, h], by simp [prefixAt]⟩

theorem finish {s u : S} (h : Inv s (count s) u) (hz : s.vg.gpr .rax = 0) : Post s u := by
  obtain ⟨d, hd, he⟩ := h.acc hz
  refine ⟨h.frame, ?_, ?_⟩
  · rw [hd, BitVec.toNat_setWidth_of_le (by decide)]
    exact d.isLt
  · rw [hd, BitVec.toNat_setWidth_of_le (by decide), ← he]
    rw [Nat.mod_eq_of_lt (show d.toNat < 256 from d.isLt)]
    exact nat_zero d

theorem iteration (s : S) (h : Bounds s) (j : Nat) (u : S) (inv : Inv s j u) (hj : j < count s) :
    ∃ v, Exec I (.seq step (.block [.vg (.alu .cmp .rdx (.imm 0))])) u (reads s j) v ∧
      I.eval (.vg .ne) v = some (decide (j + 1 < count s)) ∧ Inv s (j + 1) v := by
  have ha : InRegions (u.vg.rd ++ u.vg.wr) (u.vg.gpr .rdi) 1 := by
    rw [inv.a, inv.frame.rd, inv.frame.wr, h.rd, h.wr, List.append_nil]
    exact ⟨_, List.mem_cons_self, rind.asm.contains_byte (by simp [Region.Contains]) hj⟩
  have hb : InRegions (u.vg.rd ++ u.vg.wr) (u.vg.gpr .rsi) 1 := by
    rw [inv.b, inv.frame.rd, inv.frame.wr, h.rd, h.wr, List.append_nil]
    exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
      rind.asm.contains_byte (by simp [Region.Contains]) hj⟩
  obtain ⟨v, ev, frame, a, b, c, acc⟩ := step_run u ha hb
  have left : count v = count s - (j + 1) := by
    have rem := inv.remaining
    have one : (1 : BitVec 64) ≤ u.vg.gpr .rdx := by
      change 1 ≤ count u
      omega
    unfold count at rem ⊢
    rw [c, BitVec.toNat_sub_of_le one, rem, Nat.sub_sub]
    rfl
  refine ⟨tested v, ?_, ?_, ⟨(inv.frame.trans frame).trans (test_frame v), ?_, ?_, ?_, ?_⟩⟩
  · simpa only [reads, inv.a, inv.b, List.append_nil] using Exec.seq ev (test_run v)
  · change (tested v).vg.zf.map (!·) = _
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
    rw [hd, combine_byte, inv.frame.mem, inv.a, inv.b] at acc
    simp only [test_gpr]
    refine ⟨_, acc, ?_⟩
    rw [BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, he]
    simp only [prefixAt, List.range_succ, List.map_append, List.map_singleton]
    simp

/-- Exact trace and final invariant, even with a nonzero initial RAX. -/
theorem run (s : S) (h : Bounds s) : ∃ u, Exec I bytes s (trace s) u ∧ Inv s (count s) u := by
  unfold bytes trace
  cases hn : count s with
  | zero =>
    refine ⟨tested s, Exec.seq (test_run s) (.iteT ?_ (.block rfl)), init s⟩
    change (tested s).vg.zf = _
    simp [test_zf, hn]
  | succ m =>
    obtain ⟨u, e, inv⟩ := loop_ok (Inv s) (· < count s) (fun j => decide (j + 1 < count s))
      (reads s) 1 (iteration s h) m 0 (tested s) (init s)
      (by simp [hn]) (by simp [hn]) (by simp [hn])
    refine ⟨u, Exec.seq (test_run s) (.iteF ?_ e), by simpa using inv⟩
    change (tested s).vg.zf = _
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

end rind.x86_64.compare
