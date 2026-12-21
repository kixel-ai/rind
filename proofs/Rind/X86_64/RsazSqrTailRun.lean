module
public import Rind.X86_64.RsazSqrHeadRun
public import Rind.X86_64.RsazSqrRedTail
public import Rind.X86_64.RsazSqrCount
@[expose] public section

/-!
# The reduction's tail: adding the square's high half

After the loop, `reduceTail`'s first twelve instructions add the square's
high half (columns 36 to 71, as the head carried them) to the loop's
vector form, leaving the 36 lanes `TailInput` normalizes. Every add is
exact: the loop's lanes (`bodyB (rb 8)`) and the high half's columns
(`hiB`) sum below `2^64` (`tail_fits`), and so does the carry the
normalization sends into column 16 (`norm_fit`).
-/

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.rsaz

namespace rind.x86_64.rsaz_sqr

/-- The tail's vector registers, `ymm0` to `ymm8`, by number. -/
def treg : Nat → XReg
  | 0 => .xmm0 | 1 => .xmm1 | 2 => .xmm2 | 3 => .xmm3 | 4 => .xmm4 | 5 => .xmm5 | 6 => .xmm6 | 7 => .xmm7
  | _ => .xmm8

/-- Column `i` of the tail's lanes. -/
def tailW (g : VG.X86_64.State) (i : Nat) : BitVec 64 := lanes g (treg (i / 4)) (i % 4)

theorem tailW_holds (s : S) (k : Nat) : Holds s (treg k) (tailW s.vg) k := by
  unfold Holds tailW
  rw [show (4 * k + 1) / 4 = k by omega, show 4 * k / 4 = k by omega, show (4 * k + 3) / 4 = k by omega,
    show (4 * k + 2) / 4 = k by omega, show (4 * k + 1) % 4 = 1 by omega, show 4 * k % 4 = 0 by omega,
    show (4 * k + 3) % 4 = 3 by omega, show (4 * k + 2) % 4 = 2 by omega]
  exact ⟨xmm_lanes _ _, ymmHi_lanes _ _⟩

theorem tailW_high (s : S) (k : Nat) : Holds s (treg (k + 4)) (fun i => tailW s.vg (16 + i)) k := by
  have h := tailW_holds s (k + 4)
  simp only [Holds] at h ⊢
  rw [show 16 + (4 * k + 1) = 4 * (k + 4) + 1 by omega, show 16 + 4 * k = 4 * (k + 4) by omega,
    show 16 + (4 * k + 3) = 4 * (k + 4) + 3 by omega, show 16 + (4 * k + 2) = 4 * (k + 4) + 2 by omega]
  exact h

/-- What the loop leaves in column `i`: `ymm13`, with the carry `xmm9` in column 0, then the window. -/
def pre (o : Nat → Nat) (i : Nat) : Nat :=
  if i = 0 then o 32 + o 36 else if i < 4 then o (32 + i) else o (i - 4)

/-- Each tail lane's sum stays below `2^64`. -/
theorem tail_fits : ∀ i, i < 36 → pre (fun o => (bodyB (rb 8) o).ub) i + hiB i < 2 ^ 64 := by
  decide +kernel

/-- Column 16's lane plus the normalization's carry into it stays below `2^64`. -/
theorem norm_fit : (bodyB (rb 8) 12).ub + hiB 16 + 34359738431 < 2 ^ 64 := by
  decide +kernel

theorem carry_le (w : Nat → BitVec 64) (n : Nat) : (carry w n).toNat ≤ 34359738367 := by
  cases n with
  | zero => simp only [carry, E.toNat_zero64]; omega
  | succ n => rw [carry_succ]; have := (w n).isLt; omega

/-- Two carry passes send at most `2^35 + 63` out of the top lane. -/
theorem outgoing_le (w : Nat → BitVec 64) (n : Nat) : outgoing w n ≤ 34359738431 := by
  unfold outgoing
  have h1 := carry_le w n
  cases n with
  | zero => simp only [carry, E.toNat_zero64]; omega
  | succ n =>
    rw [carry_succ (sweep w) n, sweep_lane]
    have := carry_le w n
    have := Nat.mod_lt (w n).toNat (show 0 < 2 ^ 29 by norm_num)
    omega

theorem sum2 {x y : BitVec 64} {B B' U V : Nat} (hx : x.toNat ≤ U) (hy : y.toNat ≤ V) (h : U + V < 2 ^ 64) :
    (E.bv (.add (.leaf x B) (.leaf y B'))).toNat = x.toNat + y.toNat := by
  show (x + y).toNat = _
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]

theorem sum3 {x y z : BitVec 64} {B B' B'' U V W : Nat} (hx : x.toNat ≤ U) (hy : y.toNat ≤ V)
    (hz : z.toNat ≤ W) (h : U + V + W < 2 ^ 64) :
    (E.bv (.add (.add (.leaf x B) (.leaf y B')) (.leaf z B''))).toNat = x.toNat + y.toNat + z.toNat := by
  show (x + y + z).toNat = _
  rw [BitVec.toNat_add, BitVec.toNat_add, Nat.mod_eq_of_lt (show x.toNat + y.toNat < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (by omega)]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
set_option exponentiation.threshold 2000 in
/-- The high half's adds after the loop: `TailInput`'s lanes hold the loop's vector form plus the high
half, exactly. -/
theorem tail_run {s0 s : S} {F N R : Addr} {nw : Nat → BitVec 64} {A : Nat}
    (h : Loop s0 s F N nw (rb 9) A) (e : Env s0 F N nw)
    (hrbx : s0.vg.gpr .rbx = F + 192#64) (hrdi : s0.vg.gpr .rdi = R + 128#64)
    (wR : ∀ c, c + 32 ≤ 288 → InRegions s0.vg.wr (R + BitVec.ofNat 64 c) 32) (wR0 : InRegions s0.vg.wr R 32)
    (m15 : Holds s0 .xmm15 (fun _ => 0x1fffffff) 0)
    (x9 : ∀ i, 1 ≤ i → i < 4 → lanes s.vg .xmm9 i = 0)
    (ub : ∀ o, o < 42 → (outLane s.vg o).toNat ≤ (bodyB (rb 8) o).ub)
    (hh : ∀ i < 36, (s0.vg.mem.readW (F + BitVec.ofNat 64 (288 + 8 * i)) 64).toNat ≤ hiB i) :
    ∃ s', execBlock I (Rind.X86_64.RsazSqr.reduceTail.take 12) s = some (s', tailTr F) ∧
      TailInput s' R (tailW s'.vg) (fun i => tailW s'.vg (16 + i)) ∧
      value (tailW s'.vg) 16 + value (fun i => tailW s'.vg (16 + i)) 20 * 2 ^ 464 =
        vform (fun o => (outLane s.vg o).toNat) +
          limbs (fun o => s0.vg.mem.readW (F + BitVec.ofNat 64 (288 + o)) 64) 36 ∧
      (tailW s'.vg 16).toNat + outgoing (tailW s'.vg) 16 < 2 ^ 64 ∧
      (∀ r, r ∉ [.r12] → s'.vg.gpr r = s.vg.gpr r) ∧ s'.vg.mem = s.vg.mem ∧
      s'.vg.rd = s.vg.rd ∧ s'.vg.wr = s.vg.wr ∧ s'.lo = s.lo := by
  have rbx : s.vg.gpr .rbx = F + 192#64 := (h.gpr .rbx (by simp)).trans hrbx
  obtain ⟨s', hx, t0_0, t0_1, t0_2, t0_3, t1_0, t1_1, t1_2, t1_3, t2_0, t2_1, t2_2, t2_3, t3_0, t3_1, t3_2, t3_3,
      t4_0, t4_1, t4_2, t4_3, t5_0, t5_1, t5_2, t5_3, t6_0, t6_1, t6_2, t6_3, t7_0, t7_1, t7_2, t7_3,
      t8_0, t8_1, t8_2, t8_3, z0, z1, z2, z3, _, fr, x15, h15, mem, rd, wr, lo⟩ :=
    rtail_bv s F N (lanes s.vg) (fun c => s.vg.mem.readW (F + BitVec.ofNat 64 c) 64) h.rsp rbx
      (xmm_lanes s.vg) (ymmHi_lanes s.vg) (fun _ _ _ => rfl) (by rw [h.rd, h.wr]; exact e.rF)
      (by rw [h.rd, h.wr]; exact e.rF8)
  have x9' : ∀ i, 1 ≤ i → i < 4 → qword256 (s.vg.ymm .xmm9) i = 0 := x9
  -- The loop writes only the stack's first row, below the high half.
  have hr : ∀ i < 36, s.vg.mem.readW (F + BitVec.ofNat 64 (288 + 8 * i)) 64 =
      s0.vg.mem.readW (F + BitVec.ofNat 64 (288 + 8 * i)) 64 := by
    intro i hi
    rcases h.mem with hm | ⟨v, hm⟩
    · rw [hm]
    · rw [hm, show F + 0#64 = F + BitVec.ofNat 64 0 from rfl,
        rd_apart _ _ _ _ _ (Or.inl (by omega)) (by norm_num) (by omega)]
  have tw0 : tailW s'.vg 0 = E.bv (.add (.add (.leaf (outLane s.vg 32) 0) (.leaf (outLane s.vg 36) 0))
      (.leaf (s.vg.mem.readW (F + BitVec.ofNat 64 (288 + 8 * 0)) 64) 0)) := by
    simp only [tailW, treg, lanes, outLane, Nat.reduceDiv, Nat.reduceMod, Nat.reduceSub, Nat.reduceMul,
      Nat.reduceAdd, Nat.reduceLT, ↓reduceIte, t0_0]
  have tw13 : ∀ i, 1 ≤ i → i < 4 → tailW s'.vg i = E.bv (.add (.add (.leaf (outLane s.vg (32 + i)) 0) (.leaf 0 0))
      (.leaf (s.vg.mem.readW (F + BitVec.ofNat 64 (288 + 8 * i)) 64) 0)) := by
    intro i h1 h4
    interval_cases i <;> simp (disch := decide) only [tailW, treg, lanes, outLane, Nat.reduceDiv, Nat.reduceMod,
      Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLT, ↓reduceIte, t0_1, t0_2, t0_3, x9']
  have tw : ∀ i, 4 ≤ i → i < 36 → tailW s'.vg i = E.bv (.add (.leaf (outLane s.vg (i - 4)) 0)
      (.leaf (s.vg.mem.readW (F + BitVec.ofNat 64 (288 + 8 * i)) 64) 0)) := by
    intro i h4 h36
    interval_cases i <;> simp only [tailW, treg, lanes, outLane, vreg, Nat.reduceDiv, Nat.reduceMod,
      Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLT, ↓reduceIte, t1_0, t1_1, t1_2, t1_3,
      t2_0, t2_1, t2_2, t2_3, t3_0, t3_1, t3_2, t3_3, t4_0, t4_1, t4_2, t4_3, t5_0, t5_1, t5_2, t5_3,
      t6_0, t6_1, t6_2, t6_3, t7_0, t7_1, t7_2, t7_3, t8_0, t8_1, t8_2, t8_3]
  have hP : ∀ i < 36, (tailW s'.vg i).toNat = pre (fun o => (outLane s.vg o).toNat) i +
      (s0.vg.mem.readW (F + BitVec.ofNat 64 (288 + 8 * i)) 64).toNat := by
    intro i hi
    have fit := tail_fits i hi
    have bh := hh i hi
    rw [← hr i hi] at bh ⊢
    rcases (show i = 0 ∨ (1 ≤ i ∧ i < 4) ∨ 4 ≤ i by omega) with h0 | ⟨h1, h4⟩ | h4
    · subst h0
      simp only [pre, ite_true] at fit ⊢
      rw [tw0, sum3 (ub 32 (by decide)) (ub 36 (by decide)) bh fit]
    · simp only [pre, show i ≠ 0 by omega, h4, ite_false, ite_true] at fit ⊢
      rw [tw13 i h1 h4, sum3 (ub (32 + i) (by omega)) (show (0 : BitVec 64).toNat ≤ 0 from le_rfl) bh (by omega),
        E.toNat_zero64, Nat.add_zero]
    · simp only [pre, show i ≠ 0 by omega, show ¬i < 4 by omega, ite_false] at fit ⊢
      rw [tw i h4 hi, sum2 (ub (i - 4) (by omega)) bh fit]
  refine ⟨s', hx, ⟨?_, ?_, ?_, ⟨?_, ?_⟩, tailW_holds s' 0, tailW_holds s' 1, tailW_holds s' 2,
    tailW_holds s' 3, tailW_high s' 0, tailW_high s' 1, tailW_high s' 2, tailW_high s' 3, tailW_high s' 4⟩,
    ?_, ?_, fr, mem, rd, wr, lo⟩
  · rw [fr .rdi (by simp), h.gpr .rdi (by simp), hrdi]
  · rw [wr, h.wr]; exact wR
  · rw [wr, h.wr]; exact wR0
  · rw [Holds, xmm_lanes, ymmHi_lanes]
    simp only [lanes, z0, z1, z2, z3]
    exact ⟨rfl, rfl⟩
  · exact ⟨x15.trans (h.x15.trans m15.1), h15.trans (h.h15.trans m15.2)⟩
  · simp only [value, vform, window, limbs, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceMul,
      Nat.reduceDiv, Nat.reduceAdd, Nat.zero_add]
    simp (disch := decide) only [hP]
    simp only [pre, Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul]
    ring
  · rw [hP 16 (by decide)]
    have o16 := outgoing_le (tailW s'.vg) 16
    have u12 := ub 12 (by decide)
    have h16 := hh 16 (by decide)
    have nf := norm_fit
    simp only [pre, Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte, Nat.reduceSub, Nat.reduceAdd,
      Nat.reduceMul] at h16 ⊢
    omega

end rind.x86_64.rsaz_sqr

/-- info: 'rind.x86_64.rsaz_sqr.tail_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.rsaz_sqr.tail_run
