module
public import Rind.Aarch64.Asm
public import Rind.Aarch64.Taint
public import RindIsa.AArch64.PointSelect
public import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Proof.Framework.AArch64.Simd64
@[expose] public section

open VG VG.AArch64 Rind.AArch64.PointSelect rind.aarch64.asm rind.aarch64.taint

/-!
# P-521's comb row select, proven

`Rind.AArch64.PointSelect.prog`, the body of
`bignum_aff_point_select_p521_neon`, leaves at X0 the 144 bytes of row
`index` of the 16-row table at X1, counting from 1, where X2 holds `index`,
or zeros where no row has that index. It reads only the table, writes only
the output, and changes only caller-saved registers, so it keeps X30 for its
RET. Its branches and addresses follow X0 and X1 alone, whatever the index
and the table hold.
-/

namespace rind.aarch64.pointSelect

/-- The 16 rows of 144 bytes the routine reads, and the 144 it writes. -/
def table (s : S) : Region := ⟨s.vg.gpr .x1, 2304⟩
def out (s : S) : Region := ⟨s.vg.gpr .x0, 144⟩

/-- The one-based index. -/
def index (s : S) : Nat := (s.vg.gpr .x2).toNat

/-- Whether row `index` is one of the first `k`. -/
def Picked (s : S) (k : Nat) : Prop := 1 ≤ index s ∧ index s ≤ k

instance (s : S) (k : Nat) : Decidable (Picked s k) := by unfold Picked; infer_instance

/-- Vector `i` of the point once `k` rows are scanned: that of row `index`
if it is among them, else zero. -/
def held (s : S) (k i : Nat) : BitVec 128 :=
  if Picked s k then s.vg.mem.read (s.vg.gpr .x1 + BitVec.ofNat 64 (144 * (index s - 1) + 16 * i)) 16
  else 0

structure Pre (s : S) : Prop where
  rd : s.vg.rd = [table s]
  wr : s.vg.wr = [out s]

/-- The vector and general registers the routine changes. -/
abbrev vs : List VReg := [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v16, .v17, .v18, .v19, .v20,
  .v21, .v22, .v23, .v24, .v25, .v26, .v27, .v28, .v29]
abbrev gs : List Reg := [.x1, .x3]

/-- A doubleword in both lanes. -/
def dup (x : BitVec 64) : BitVec 128 := ofVDwords x x

theorem dup_lo (x : BitVec 64) : vdword (dup x) 0 = x := vdword_ofVDwords_0 x x

theorem dup_hi (x : BitVec 64) : vdword (dup x) 1 = x := vdword_ofVDwords_1 x x

theorem cmeq_dup (a b : BitVec 64) :
    VArr.map2 .d2 (fun w x y => if x = y then BitVec.allOnes w else 0) (dup a) (dup b) =
      if a = b then BitVec.allOnes 128 else 0 := by
  simp only [VArr.map2, dup_lo, dup_hi]
  split <;> decide

theorem add_dup (a b : BitVec 64) :
    VArr.map2 .d2 (fun _ x y => x + y) (dup a) (dup b) = dup (a + b) := by
  simp only [VArr.map2, dup_lo, dup_hi]; rfl

theorem bit_ite (d n : BitVec 128) (c : Prop) [Decidable c] :
    VSelOp.eval .bit d n (if c then BitVec.allOnes 128 else 0) = if c then n else d := by
  split
  · simp only [VSelOp.eval, BitVec.and_allOnes, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  · simp [VSelOp.eval]

structure Inv (s : S) (k : Nat) (u : S) : Prop where
  frame : Frame s u vs gs
  mem : u.vg.mem = s.vg.mem
  ptr : u.vg.gpr .x1 = s.vg.gpr .x1 + BitVec.ofNat 64 (144 * k)
  count : u.vg.gpr .x3 = BitVec.ofNat 64 (16 - k)
  want : u.vg.v .v16 = dup (s.vg.gpr .x2)
  counter : u.vg.v .v17 = dup (BitVec.ofNat 64 (k + 1))
  one : u.vg.v .v18 = dup 1
  acc : ∀ i < 9, u.vg.v (accs.getD i .v0) = held s k i

theorem run_block {is : List Ins} {s u : S} {t : List Leak} {P : S → Prop}
    (e : execBlock I is s = some (u, t)) (post : P u) :
    ∃ u, Exec I (.block is) s t u ∧ P u := ⟨_, .block e, post⟩

theorem run_block' {is : List Ins} {s u : S} {t : List Leak} {P : S → Prop}
    (e : execBlock I is s = some (u, t)) (post : P u) :
    ∃ t u, Exec I (.block is) s t u ∧ P u := ⟨_, _, .block e, post⟩

set_option maxHeartbeats 1000000 in
theorem setup_run (s : S) : ∃ u, Exec I (.block setup) s [] u ∧ Inv s 0 u := by
  apply run_block
  · rw [execBlock_acc]
    a64_run [setup, accs, vop, List.map_cons, List.map_nil]
    rfl
  · have none : ¬ Picked s 0 := fun h => by have := h.1; have := h.2; omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · a64_out
    · simp only [mem_setV, mem_write]
    · simp only [gpr_setV, gpr_write, reduceCtorEq, ↓reduceIte]
      simp
    · simp only [gpr_write, ↓reduceIte]
      decide
    · simp only [v_setV, v_write, reduceCtorEq, ↓reduceIte, dup]
    · simp only [v_setV, v_write, reduceCtorEq, ↓reduceIte, dup]
      decide
    · simp only [v_setV, v_write, reduceCtorEq, ↓reduceIte, dup]
      decide
    · intro i hi
      interval_cases i <;> simp [accs, held, none]

theorem held_succ (s : S) (k i : Nat) (hk : k < 16) :
    held s (k + 1) i = if BitVec.ofNat 64 (k + 1) = s.vg.gpr .x2 then
      s.vg.mem.read (s.vg.gpr .x1 + BitVec.ofNat 64 (144 * k + 16 * i)) 16 else held s k i := by
  have e : BitVec.ofNat 64 (k + 1) = s.vg.gpr .x2 ↔ k + 1 = index s := by
    unfold index; constructor
    · intro h; rw [← h, BitVec.toNat_ofNat]; omega
    · intro h; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; omega
  unfold held Picked
  by_cases h : k + 1 = index s
  · simp only [e.mpr h, ↓reduceIte, show 1 ≤ index s ∧ index s ≤ k + 1 by omega,
      show index s - 1 = k by omega, and_self]
  · simp only [show ¬ BitVec.ofNat 64 (k + 1) = s.vg.gpr .x2 from fun x => h (e.mp x), ↓reduceIte,
      show (1 ≤ index s ∧ index s ≤ k + 1) ↔ (1 ≤ index s ∧ index s ≤ k) by omega]

/-- Each of the row's nine loads lies in the table. -/
theorem load {s u : S} {k : Nat} (pre : Pre s) (inv : Inv s k u) (hk : k < 16) (off : Nat) (h : off ≤ 128) :
    InRegions (u.vg.rd ++ u.vg.wr) (u.vg.gpr .x1 + BitVec.ofNat 64 off) 16 := by
  refine ⟨table s, by rw [inv.frame.rd, pre.rd]; simp, ?_⟩
  rw [inv.ptr, add_ofNat]
  exact rind.asm.contains_of (off := 144 * k + off)
    (by rw [add_sub_left, BitVec.toNat_ofNat]; exact Nat.mod_le _ _) (by omega)

set_option maxHeartbeats 4000000 in
theorem step {s u : S} {k : Nat} (pre : Pre s) (inv : Inv s k u) (hk : k < 16) :
    ∃ t v, Exec I (.block row) u t v ∧ v.vg.read .x .x3 = BitVec.ofNat 64 (16 - (k + 1)) ∧
      Inv s (k + 1) v := by
  have l0 : InRegions (u.vg.rd ++ u.vg.wr) (u.vg.gpr .x1) 16 := by
    simpa using load pre inv hk 0 (by omega)
  have l16 := load pre inv hk 16 (by omega)
  have l32 := load pre inv hk 32 (by omega)
  have l48 := load pre inv hk 48 (by omega)
  have l64 := load pre inv hk 64 (by omega)
  have l80 := load pre inv hk 80 (by omega)
  have l96 := load pre inv hk 96 (by omega)
  have l112 := load pre inv hk 112 (by omega)
  have l128 := load pre inv hk 128 (by omega)
  apply run_block'
  · rw [execBlock_acc]
    a64_run [row, accs, loads, vop, VG.AArch64.addr, Rind.AArch64.ldQ, List.zip_cons_cons,
      List.zip_nil_left, Int.reduceAdd, Int.reduceMod, Int.reduceLE, Int.reduceLT, BitVec.ofInt_ofNat]
    rfl
  have count (x : BitVec 64) (h : x = BitVec.ofNat 64 (16 - k)) :
      x - BitVec.ofNat 64 1 = BitVec.ofNat 64 (16 - (k + 1)) := by
    rw [h, ofNat_sub _ _ (by omega) (by omega)]; congr 1
  refine ⟨?_, inv.frame.trans ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [read_x, gpr_write, ↓reduceIte]
    exact count _ inv.count
  · a64_out
  · simp only [mem_write, mem_setV]; exact inv.mem
  · simp only [gpr_write, gpr_setV, ↓reduceIte, reduceCtorEq]
    rw [inv.ptr, add_ofNat, show 144 * k + 144 = 144 * (k + 1) by ring]
  · simp only [gpr_write, ↓reduceIte]
    exact count _ inv.count
  · simp only [v_write, v_setV, ↓reduceIte, reduceCtorEq]; exact inv.want
  · simp only [v_write, v_setV, ↓reduceIte, reduceCtorEq]
    rw [inv.counter, inv.one, add_dup]; congr 1; bv_omega
  · simp only [v_write, v_setV, ↓reduceIte, reduceCtorEq]; exact inv.one
  · intro i hi
    rw [held_succ s k i hk, ← inv.acc i hi]
    interval_cases i <;>
      simp only [accs, List.getD_cons_zero, List.getD_cons_succ, v_write, v_setV, ↓reduceIte, reduceCtorEq,
        inv.want, inv.counter, cmeq_dup, bit_ite, inv.ptr, inv.mem, add_ofNat, Nat.reduceMul, Nat.add_zero]

theorem loop {s : S} (pre : Pre s) (m k : Nat) (left : k + m = 15) (u : S) (inv : Inv s k u) :
    ∃ t v, Exec I (.loop (.block row) (.vg (.nonzero .x .x3))) u t v ∧ Inv s 16 v := by
  induction m generalizing k u with
  | zero =>
    obtain ⟨_, v, e, c, b⟩ := step pre inv (by omega)
    obtain rfl : k = 15 := by omega
    refine ⟨_, v, .loopExit e ?_, b⟩
    change some (v.vg.read .x .x3 != 0) = _
    rw [c]; rfl
  | succ m ih =>
    obtain ⟨_, v, e, c, b⟩ := step pre inv (by omega)
    obtain ⟨_, w, ew, bw⟩ := ih (k + 1) (by omega) v b
    refine ⟨_, w, .loopNext e ?_ ew, bw⟩
    change some (v.vg.read .x .x3 != 0) = _
    rw [c]
    simp only [ne_eq, bne_iff_ne, Option.some.injEq]
    bv_omega

structure Post (s u : S) : Prop where
  frame : Frame s u vs gs
  mem : ∀ x, ¬ (out s).Contains x 1 → u.vg.mem x = s.vg.mem x
  out : ∀ i < 9, u.vg.mem.read (s.vg.gpr .x0 + BitVec.ofNat 64 (16 * i)) 16 = held s 16 i

/-- A 16-byte store at `o` from `a` leaves the 16 bytes at `j` unless `j = o`, for
offsets `o` and `j` that are multiples of 16 within the output. -/
theorem read_write16 (m : Mem) (a : Addr) (o j : Nat) (v : BitVec 128) (ho : o ≤ 128) (hj : j ≤ 128)
    (ho16 : o % 16 = 0) (hj16 : j % 16 = 0) :
    (m.write (a + BitVec.ofNat 64 o) 16 v).read (a + BitVec.ofNat 64 j) 16 =
      if o = j then v else m.read (a + BitVec.ofNat 64 j) 16 := by
  split
  · subst o
    apply Mem.read_eq_of_bytes
    intro i hi
    simp only [Mem.write, Mem.sub_ofNat_toNat _ (show i < 2 ^ 64 by omega), hi, ↓reduceIte]
  · apply Mem.read_write_sep _ (by decide)
    intro x hx hy
    bv_omega

/-- The store from `a` leaves each byte at least 144 bytes on. -/
theorem write_far (m : Mem) (a x : Addr) (o : Nat) (v : BitVec 128) (ho : o ≤ 128)
    (hx : 144 ≤ (x - a).toNat) : m.write (a + BitVec.ofNat 64 o) 16 v x = m x :=
  write_other _ _ _ _ _ (by bv_omega)

set_option maxHeartbeats 2000000 in
theorem store_run {s u : S} (pre : Pre s) (inv : Inv s 16 u) :
    ∃ t w, Exec I (.block store) u t w ∧ Post s w := by
  have x0 : u.vg.gpr .x0 = s.vg.gpr .x0 := inv.frame.gpr .x0 (by decide)
  have st (o : Nat) (h : o ≤ 128) : InRegions u.vg.wr (u.vg.gpr .x0 + BitVec.ofNat 64 o) 16 := by
    refine ⟨out s, by rw [inv.frame.wr, pre.wr]; simp, ?_⟩
    rw [x0]
    exact rind.asm.contains_of (off := o)
      (by rw [add_sub_left, BitVec.toNat_ofNat]; exact Nat.mod_le _ _) (by omega)
  have s0 := st 0 (by omega)
  have s16 := st 16 (by omega)
  have s32 := st 32 (by omega)
  have s48 := st 48 (by omega)
  have s64 := st 64 (by omega)
  have s80 := st 80 (by omega)
  have s96 := st 96 (by omega)
  have s112 := st 112 (by omega)
  have s128 := st 128 (by omega)
  apply run_block'
  · rw [execBlock_acc]
    a64_run [store, VG.AArch64.addr]
    rfl
  refine ⟨inv.frame.trans ?_, ?_, ?_⟩
  · a64_out
  · intro x hx
    have far := rind.asm.outside hx
    simp only [mem_setMem, x0]
    repeat rw [write_far _ _ _ _ _ (by omega) far]
    rw [inv.mem]
  · intro i hi
    have acc := inv.acc i hi
    simp only [mem_setMem, x0]
    interval_cases i <;>
      simp only [accs, List.getD_cons_zero, List.getD_cons_succ] at acc <;>
      simp (disch := decide) only [Nat.reduceMul, read_write16, Nat.reduceEqDiff, ↓reduceIte, acc]

theorem correct (s : S) (pre : Pre s) : ∃ t u, Exec I prog s t u ∧ Post s u := by
  obtain ⟨u, eu, iu⟩ := setup_run s
  obtain ⟨_, v, ev, iv⟩ := loop pre 15 0 rfl u iu
  obtain ⟨_, w, ew, pw⟩ := store_run pre iv
  exact ⟨_, w, .seq eu (.seq ev ew), pw⟩

/-- X0 and X1, the output and table addresses, are public; the index and
every byte of the table are not. -/
def Pub : S → S → Prop := Agree [] ⟨3, false⟩

/-- The taint check: every branch and address follows X0, X1 and X3, whose
count starts from a constant. -/
theorem constant_time : ConstantTime I (fun _ => True) Pub prog := by
  apply constantTime_of_check (a' := ⟨11, false⟩)
  decide +kernel

end rind.aarch64.pointSelect

/-- info: 'rind.aarch64.pointSelect.correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.pointSelect.correct

/-- info: 'rind.aarch64.pointSelect.constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.pointSelect.constant_time
