module
public import Rind.X86_64.Kraken.State

/-!
# Kraken's whole-register vector operations, lane by lane

Kraken defines its VEX and EVEX operations on the whole register, VG on each
128-bit lane. These lemmas characterize Kraken's results bit by bit and cut
them at a lane boundary.
-/

@[expose] public section
namespace Rind.X86_64.Ground

/-- Bit `j` of `ofLanes` comes from lane `j / c`. -/
theorem ofLanes_getLsbD {w c : Nat} (f : Nat → BitVec c) {j : Nat} (hc : 0 < c) (hj : j < w) :
    (BitVec.ofLanes w c f).getLsbD j = (decide (j / c < w / c) && (f (j / c)).getLsbD (j % c)) := by
  have hdm := Nat.div_add_mod j c
  have hml := Nat.mod_lt j hc
  suffices key : ∀ n,
      ((List.range n).foldl (fun acc i => acc ||| ((f i).setWidth w <<< (c * i))) 0#w).getLsbD j =
        (decide (j / c < n) && (f (j / c)).getLsbD (j % c)) from key _
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      BitVec.getLsbD_or, ih, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    rcases Nat.lt_trichotomy (j / c) n with h | h | h
    · have : j < c * n := by
        have := (Nat.div_lt_iff_lt_mul hc).mp h; rw [Nat.mul_comm]; exact this
      simp [h, this, show j / c < n + 1 by omega]
    · subst h
      have e : j - c * (j / c) = j % c := by omega
      simp [hj, e, hml, show ¬ j < c * (j / c) by omega, show j % c < w by omega]
    · have : c * (n + 1) ≤ j := by
        have := (Nat.le_div_iff_mul_le hc).mp (show n + 1 ≤ j / c by omega); rw [Nat.mul_comm]; exact this
      have hge : c ≤ j - c * n := by rw [Nat.mul_succ] at this; omega
      simp [show ¬ j / c < n by omega, show ¬ j / c < n + 1 by omega,
        BitVec.getLsbD_of_ge _ _ hge]

private theorem finFoldl {α} (n : Nat) (f : α → Nat → α) (x : α) :
    Fin.foldl n (fun acc i => f acc i.val) x = (List.range n).foldl f x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Fin.foldl_succ_last, List.range_succ, List.foldl_append]; simp [ih]

private theorem Tuple.get_ofFn {α} : ∀ {n} (f : Fin n → α) (i : Fin n), Tuple.get (Tuple.ofFn f) i = f i
  | 0, _, i => i.elim0
  | 1, _, ⟨0, _⟩ => rfl
  | _ + 2, f, ⟨0, _⟩ => rfl
  | n + 2, f, ⟨i + 1, h⟩ => by
    change Tuple.get (Tuple.ofFn fun i => f i.succ) ⟨i, _⟩ = _
    rw [Tuple.get_ofFn]; rfl

/-- `Lanes.get` reads back what `Lanes.ofFn` stored. -/
theorem Lanes.get_ofFn {lw : LaneWidth} {sw : AvxWidth} (f) (h : lw.bits < sw.bits) (i) :
    (Lanes.ofFn lw sw f h).get i = f i := by
  cases lw <;> cases sw <;> first | exact absurd h (by decide) | exact Tuple.get_ofFn f i

/-- `ofLanes` reads its lane function only below the lane count. -/
theorem ofLanes_congr {w c : Nat} {f g : Nat → BitVec c} (eq : ∀ i < w / c, f i = g i) :
    BitVec.ofLanes w c f = BitVec.ofLanes w c g := by
  unfold BitVec.ofLanes
  suffices ∀ (l : List Nat) (x : BitVec w), (∀ i ∈ l, i < w / c) →
      l.foldl (fun acc i => acc ||| ((f i).setWidth w <<< (c * i))) x =
        l.foldl (fun acc i => acc ||| ((g i).setWidth w <<< (c * i))) x from
    this _ _ fun i hi => List.mem_range.mp hi
  intro l
  induction l with
  | nil => intros; rfl
  | cons i l ih =>
    intro x hl
    simp only [List.foldl_cons, eq i (hl i List.mem_cons_self)]
    exact ih _ fun j hj => hl j (List.mem_cons_of_mem _ hj)

/-- Kraken's packed lanes as `ofLanes` of their values. -/
theorem Lanes.toBitVec_ofFn {lw : LaneWidth} {sw : AvxWidth} (f) (h : lw.bits < sw.bits) :
    (Lanes.ofFn lw sw f h).toBitVec =
      BitVec.ofLanes sw.bits lw.bits fun i => if hi : i < sw.bits / lw.bits then f ⟨i, hi⟩ else 0 := by
  unfold Lanes.toBitVec BitVec.ofLanes
  rw [← finFoldl]
  congr; funext acc i; simp [Lanes.get_ofFn, i.isLt]

/-- Lane `i` of a packed operation combines lane `i` of each input. -/
theorem packed_ofLanes {sw : AvxWidth} (lw : LaneWidth)
    (op : BitVec lw.bits → BitVec lw.bits → BitVec lw.bits) (a b : BitVec sw.bits) (h) :
    BitVec.packedBinOp lw op a b h =
      BitVec.ofLanes sw.bits lw.bits fun i => op (a.lane lw.bits i) (b.lane lw.bits i) := by
  unfold BitVec.packedBinOp Lanes.zipWith BitVec.toLanes
  rw [Lanes.toBitVec_ofFn]
  apply ofLanes_congr
  intro i hi
  simp [hi, Lanes.get_ofFn, BitVec.lane]

/-- Lane `i` of a lane map applies the function to lane `i`. -/
theorem map_ofLanes {sw : AvxWidth} (lw : LaneWidth) (f : BitVec lw.bits → BitVec lw.bits)
    (a : BitVec sw.bits) (h) :
    BitVec.mapLanes lw f a h = BitVec.ofLanes sw.bits lw.bits fun i => f (a.lane lw.bits i) := by
  unfold BitVec.mapLanes Lanes.map BitVec.toLanes
  rw [Lanes.toBitVec_ofFn]
  apply ofLanes_congr
  intro i hi
  simp [hi, Lanes.get_ofFn, BitVec.lane]

/-- Bit `j` of packed lanes comes from lane `j / lw.bits`. -/
theorem Lanes.toBitVec_getLsbD {lw : LaneWidth} {sw : AvxWidth} (l : Lanes lw sw) {j : Nat}
    (hj : j < sw.bits) :
    l.toBitVec.getLsbD j = (l.get ⟨j / lw.bits, by
      have := l.bits_lt; cases lw <;> cases sw <;> simp at this hj ⊢ <;> omega⟩).getLsbD (j % lw.bits) := by
  have pos : 0 < lw.bits := by cases lw <;> decide
  let g (i : Nat) : BitVec lw.bits := if h : i < sw.bits / lw.bits then l.get ⟨i, h⟩ else 0
  have e : l.toBitVec = BitVec.ofLanes sw.bits lw.bits g := by
    unfold Lanes.toBitVec BitVec.ofLanes
    rw [← finFoldl]
    congr; funext acc i; simp [g, i.isLt]
  rw [e, ofLanes_getLsbD g pos hj]
  have lt : j / lw.bits < sw.bits / lw.bits := by
    have := l.bits_lt; cases lw <;> cases sw <;> simp at this hj ⊢ <;> omega
  simp [g, lt]

/-- Bit `j` of a packed operation applies it to the lanes containing `j`. -/
theorem packed_getLsbD {sw : AvxWidth} (lw : LaneWidth) (op : BitVec lw.bits → BitVec lw.bits → BitVec lw.bits)
    (a b : BitVec sw.bits) (h : lw.bits < sw.bits) {j : Nat} (hj : j < sw.bits) :
    (BitVec.packedBinOp lw op a b h).getLsbD j =
      (op (a.extractLsb' (lw.bits * (j / lw.bits)) lw.bits)
        (b.extractLsb' (lw.bits * (j / lw.bits)) lw.bits)).getLsbD (j % lw.bits) := by
  unfold BitVec.packedBinOp
  rw [Lanes.toBitVec_getLsbD _ hj]
  simp only [Lanes.zipWith, BitVec.toLanes, Lanes.get_ofFn]

/-- A lane of a concatenation lies in one half when lanes divide the low half. -/
theorem lane_append {n m c : Nat} (x1 : BitVec n) (x0 : BitVec m) (p : Nat)
    (hm : m % c = 0) :
    (x1 ++ x0).extractLsb' (c * p) c =
      if c * p < m then x0.extractLsb' (c * p) c else x1.extractLsb' (c * p - m) c := by
  split
  · apply BitVec.extractLsb'_append_eq_of_add_le
    obtain ⟨q, rfl⟩ : ∃ q, m = c * q := ⟨m / c, (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm)).symm⟩
    have : p < q := Nat.lt_of_mul_lt_mul_left (by assumption)
    have := Nat.mul_le_mul_left c (show p + 1 ≤ q by omega)
    rw [Nat.mul_succ] at this; exact this
  · exact BitVec.extractLsb'_append_eq_of_le (by omega)

/-- Kraken's lanewise operation on a register is the same operation on
each of its halves. -/
theorem packed_append {sw sw' : AvxWidth} (hw : sw'.bits + sw'.bits = sw.bits) {lw : LaneWidth}
    (op : BitVec lw.bits → BitVec lw.bits → BitVec lw.bits)
    (h₁ : lw.bits < sw.bits) (h₂ : lw.bits < sw'.bits) (ah al bh bl : BitVec sw'.bits) :
    BitVec.packedBinOp lw op ((ah ++ al).cast hw) ((bh ++ bl).cast hw) h₁ =
      (BitVec.packedBinOp lw op ah bh h₂ ++ BitVec.packedBinOp lw op al bl h₂).cast hw := by
  have pos : 0 < lw.bits := by cases lw <;> decide
  have dvd : sw'.bits % lw.bits = 0 := by cases lw <;> cases sw' <;> simp at h₂ ⊢
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [packed_getLsbD _ _ _ _ _ hj, BitVec.getLsbD_cast, BitVec.getLsbD_append]
  simp only [BitVec.extractLsb'_cast]
  rw [lane_append ah al _ dvd, lane_append bh bl _ dvd]
  have mod := Nat.mod_lt j pos
  have dm := Nat.div_add_mod j lw.bits
  by_cases lo : j < sw'.bits
  · have : lw.bits * (j / lw.bits) < sw'.bits := by omega
    simp only [this, ↓reduceIte, lo]
    rw [packed_getLsbD _ _ _ _ _ lo]
  · have : ¬ lw.bits * (j / lw.bits) < sw'.bits := by
      cases lw <;> cases sw' <;> simp only [LaneWidth.bits, AvxWidth.bits] at * <;> omega
    simp only [this, ↓reduceIte, lo]
    have hi : j - sw'.bits < sw'.bits := by omega
    rw [packed_getLsbD _ _ _ _ _ hi]
    have r : (j - sw'.bits) % lw.bits = j % lw.bits := by
      cases lw <;> cases sw' <;> simp only [LaneWidth.bits, AvxWidth.bits] at * <;> omega
    have s : lw.bits * (j / lw.bits) - sw'.bits = lw.bits * ((j - sw'.bits) / lw.bits) := by
      cases lw <;> cases sw' <;> simp only [LaneWidth.bits, AvxWidth.bits] at * <;> omega
    rw [r, s]

/-- Kraken's byte shuffle stays within 16-byte blocks, so it splits at a
block boundary. -/
theorem shuffle_append {n q : Nat} (a1 m1 : BitVec n) (a0 m0 : BitVec q) (hq : q % 128 = 0) :
    (a1 ++ a0).shuffleBytes (m1 ++ m0) = a1.shuffleBytes m1 ++ a0.shuffleBytes m0 := by
  have h8 : q % 8 = 0 := by omega
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  unfold BitVec.shuffleBytes
  rw [ofLanes_getLsbD _ (by decide) hj, BitVec.getLsbD_append]
  simp only [BitVec.lane]
  simp only [lane_append m1 m0 (j / 8) h8]
  by_cases lo : j < q
  · simp only [ofLanes_getLsbD (c := 8) _ (by decide) lo, lo, show 8 * (j / 8) < q by omega, ↓reduceIte,
      show j / 8 < (n + q) / 8 by omega, show j / 8 < q / 8 by omega, decide_true, Bool.true_and]
    split <;> rename_i msb <;> simp only [msb, Bool.false_eq_true, ↓reduceIte]
    · simp only [lane_append a1 a0 _ h8, show 8 * (16 * (j / 8 / 16) +
          (BitVec.extractLsb' (8 * (j / 8)) 8 m0).toNat % 16) < q by omega, ↓reduceIte]
  · have hn : j - q < n := by omega
    have e : 8 * (j / 8) - q = 8 * ((j - q) / 8) := by omega
    simp only [ofLanes_getLsbD (c := 8) _ (by decide) hn, lo, show ¬ 8 * (j / 8) < q by omega, ↓reduceIte, e,
      show (j - q) % 8 = j % 8 by omega, show (j / 8 < (n + q) / 8) = ((j - q) / 8 < n / 8) by
        apply propext; omega]
    split <;> rename_i msb <;> simp only [msb, Bool.false_eq_true, ↓reduceIte]
    · simp only [lane_append a1 a0 _ h8, show ¬ 8 * (16 * (j / 8 / 16) +
          (BitVec.extractLsb' (8 * ((j - q) / 8)) 8 m1).toNat % 16) < q by omega, ↓reduceIte,
        show 8 * (16 * (j / 8 / 16) + (BitVec.extractLsb' (8 * ((j - q) / 8)) 8 m1).toNat % 16) - q =
          8 * (16 * ((j - q) / 8 / 16) + (BitVec.extractLsb' (8 * ((j - q) / 8)) 8 m1).toNat % 16) by
          omega]

private theorem ite_append {p : Prop} [Decidable p] {n m : Nat} (x1 y1 : BitVec n) (x0 y0 : BitVec m) :
    (if p then x1 ++ x0 else y1 ++ y0) = (if p then x1 else y1) ++ (if p then x0 else y0) := by
  split <;> rfl

private theorem and_congr' {a b c d : Bool} (h₁ : a = b) (h₂ : c = d) : (a && c) = (b && d) := by
  rw [h₁, h₂]
private theorem getLsbD_congr {w : Nat} {x y : BitVec w} {i j : Nat} (h₁ : x = y) (h₂ : i = j) :
    x.getLsbD i = y.getLsbD j := by
  rw [h₁, h₂]
private theorem extract_congr {w s t n : Nat} {x y : BitVec w} (h₁ : s = t) (h₂ : x = y) :
    x.extractLsb' s n = y.extractLsb' t n := by
  rw [h₁, h₂]

/-- Kraken interleaves within 16-byte blocks, so it splits at a block boundary. -/
theorem unpack_append (lw : Width) (high : Bool) {n q : Nat} (a1 b1 : BitVec n) (a0 b0 : BitVec q)
    (hq : q % 128 = 0) :
    BitVec.unpack lw.bits high (a1 ++ a0) (b1 ++ b0) =
      BitVec.unpack lw.bits high a1 b1 ++ BitVec.unpack lw.bits high a0 b0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  unfold BitVec.unpack
  have pos : 0 < lw.bits := by cases lw <;> decide
  have dvd : q % lw.bits = 0 := by cases lw <;> simp only [Width.bits] <;> omega
  rw [ofLanes_getLsbD _ pos hj, BitVec.getLsbD_append]
  simp only [BitVec.lane, ite_append]
  rw [lane_append _ _ _ dvd]
  by_cases lo : j < q
  · rw [ofLanes_getLsbD _ pos lo]
    simp only [lo, ↓reduceIte]
    cases lw <;> cases high <;>
      simp only [Width.bits, Bool.false_eq_true, ↓reduceIte, Nat.reduceDiv, Nat.reduceMul, Nat.add_zero] at * <;>
      rw [ite_eq_left (by omega)]
    all_goals
      congr 1
      simp only [decide_eq_decide]; omega
  · have hi : j - q < n := by omega
    rw [ofLanes_getLsbD _ pos hi]
    simp only [lo, ↓reduceIte]
    cases lw <;> cases high <;>
      simp only [Width.bits, Bool.false_eq_true, ↓reduceIte, Nat.reduceDiv, Nat.reduceMul, Nat.add_zero] at * <;>
      rw [ite_eq_right (by omega)]
    all_goals
      refine and_congr' ?_ (getLsbD_congr (extract_congr ?_ ?_) ?_)
      · simp only [decide_eq_decide]; omega
      · omega
      · split <;> split <;> first | rfl | (simp_all; omega)
      · omega

private theorem select_getLsbD {w : Nat} (imm : BitVec 8) (t : Nat → BitVec w) (j : Nat) :
    ∀ (l : List Nat) (x : BitVec w),
      (l.foldl (fun acc k => if imm.getLsbD k then acc ||| t k else acc) x).getLsbD j =
        (x.getLsbD j || l.any fun k => imm.getLsbD k && (t k).getLsbD j)
  | [], _ => by simp
  | k :: l, x => by
    rw [List.foldl_cons, select_getLsbD imm t j l]
    by_cases h : imm.getLsbD k <;> simp [h, Bool.or_assoc]

/-- Bit `j` of ternary logic is the immediate bit the three input bits index. -/
theorem ternary_getLsbD {w : Nat} (a b c : BitVec w) (imm : BitVec 8) {j : Nat} (hj : j < w) :
    (BitVec.ternaryLogic a b c imm).getLsbD j =
      imm.getLsbD ((a.getLsbD j).toNat * 4 + (b.getLsbD j).toNat * 2 + (c.getLsbD j).toNat) := by
  unfold BitVec.ternaryLogic
  rw [select_getLsbD]
  have pick (bit : Bool) (v : BitVec w) :
      (if bit then v else ~~~v).getLsbD j = (bit == v.getLsbD j) := by
    cases bit <;> simp [hj]
  simp only [BitVec.getLsbD_zero, Bool.false_or, BitVec.getLsbD_and, pick]
  cases a.getLsbD j <;> cases b.getLsbD j <;> cases c.getLsbD j <;> simp [List.range, List.range.loop]

/-- Ternary logic is bitwise, so it splits anywhere. -/
theorem ternary_append {n q : Nat} (a1 b1 c1 : BitVec n) (a0 b0 c0 : BitVec q) (imm : BitVec 8) :
    BitVec.ternaryLogic (a1 ++ a0) (b1 ++ b0) (c1 ++ c0) imm =
      BitVec.ternaryLogic a1 b1 c1 imm ++ BitVec.ternaryLogic a0 b0 c0 imm := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [ternary_getLsbD _ _ _ _ hj, BitVec.getLsbD_append]
  simp only [BitVec.getLsbD_append]
  by_cases lo : j < q
  · simp only [lo, ↓reduceIte, ternary_getLsbD _ _ _ _ lo]
  · simp only [lo, ↓reduceIte, ternary_getLsbD _ _ _ _ (show j - q < n by omega)]

/-- VG's per-lane ternary logic is Kraken's, which is bitwise. -/
theorem ternlog_eq (a b c : BitVec 128) (imm : BitVec 8) :
    VG.X86_64.ternlog a b c imm = BitVec.ternaryLogic a b c imm := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [ternary_getLsbD _ _ _ _ hj]
  unfold VG.X86_64.ternlog
  rw [select_getLsbD]
  have pick (bit : Bool) (v : BitVec 128) :
      (if bit then v else ~~~v).getLsbD j = (bit == v.getLsbD j) := by
    cases bit <;> simp [hj]
  simp only [BitVec.getLsbD_and, pick]
  cases a.getLsbD j <;> cases b.getLsbD j <;> cases c.getLsbD j <;>
    simp [List.range, List.range.loop, Nat.testBit]

end Rind.X86_64.Ground
