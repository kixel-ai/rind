module
public import Rind.X86_64.RsazSqrNine
public import Rind.X86_64.RsazSqrRedHead
public import Rind.X86_64.RsazSqrSteps
@[expose] public section

/-!
# The reduction's head: from the square's columns to the loop's first head

`reduceHead` carries columns 32 to 40 once, loads columns 4 to 35 into the
window and starts column 0's digit `q₀`. `head_run` gives the loop's
invariant at its first head, holding `low fw` (the low 36 columns, with
the carried ones), and the split that `low fw` and the carried high half
make of the square's 72 columns.
-/

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.rsaz

namespace rind.x86_64.rsaz_sqr

/-- The low 36 columns once columns 32 to 35 are carried into their successors. -/
def low (fw : Nat → BitVec 64) : Nat :=
  limbs fw 32 + (fw 256).toNat % 2 ^ 29 * 2 ^ (29 * 32) +
    ((fw 264).toNat % 2 ^ 29 + (fw 256).toNat / 2 ^ 29) * 2 ^ (29 * 33) +
    ((fw 272).toNat % 2 ^ 29 + (fw 264).toNat / 2 ^ 29) * 2 ^ (29 * 34) +
    ((fw 280).toNat % 2 ^ 29 + (fw 272).toNat / 2 ^ 29) * 2 ^ (29 * 35)

/-- A carried column: its low 29 bits plus the previous column's carry. -/
theorem carried (x y : BitVec 64) (B B' : Nat) :
    (E.bv (.add (.mask (.leaf x B)) (.shr (.leaf y B')))).toNat = x.toNat % 2 ^ 29 + y.toNat / 2 ^ 29 := by
  have := x.isLt; have := y.isLt
  exact E.toNat_bv (.add (.mask (.leaf x 18446744073709551615)) (.shr (.leaf y 18446744073709551615)))
    ⟨by simp only [E.ok]; omega, by simp only [E.ok]; omega⟩ (by sq_fits)

/-- Column 32: its low 29 bits. -/
theorem carried0 (x : BitVec 64) (B : Nat) :
    (E.bv (.add (.mask (.leaf x B)) (.leaf 0 0))).toNat = x.toNat % 2 ^ 29 := by
  have := x.isLt
  exact E.toNat_bv (.add (.mask (.leaf x 18446744073709551615)) (.leaf 0 0))
    ⟨by simp only [E.ok]; omega, by simp only [E.ok]; decide⟩ (by sq_fits)

/-- Column 40: the previous column's carry added in full. -/
theorem carried40 (x y : BitVec 64) (B B' : Nat) (h : x.toNat ≤ 9223372036854775807) :
    (E.bv (.add (.leaf x B) (.shr (.leaf y B')))).toNat = x.toNat + y.toNat / 2 ^ 29 := by
  have := y.isLt
  exact E.toNat_bv (.add (.leaf x 9223372036854775807) (.shr (.leaf y 18446744073709551615)))
    ⟨h, by simp only [E.ok]; omega⟩ (by sq_fits)

/-- Columns 41 to 43, untouched. -/
theorem plain (x : BitVec 64) (B : Nat) : (E.bv (.add (.leaf x B) (.leaf 0 0))).toNat = x.toNat := by
  show (x + 0#64).toNat = x.toNat
  simp

/-- A carried column is below `2^29 + 2^35`. -/
theorem carried_le (x y : BitVec 64) (B B' : Nat) :
    (E.bv (.add (.mask (.leaf x B)) (.shr (.leaf y B')))).toNat ≤ 68719476736 := by
  rw [carried]; have := x.isLt; have := y.isLt; omega

/-- The high half's columns 36 to 71 once the head carries them: 36 to 39 carried, the rest as squared
plus at most column 39's carry. -/
def hiB (i : Nat) : Nat := if i < 4 then 68719476736 else colBound 4 (36 + i) + 68719476736

theorem leaf_bv (x : BitVec 64) (B : Nat) : (E.leaf x B).bv = x := rfl

theorem v4_0 (a b c d : BitVec 64) : qword256 (v4 a b c d) 0 = a := q256_0 d c b a
theorem v4_1 (a b c d : BitVec 64) : qword256 (v4 a b c d) 1 = b := q256_1 d c b a
theorem v4_2 (a b c d : BitVec 64) : qword256 (v4 a b c d) 2 = c := q256_2 d c b a
theorem v4_3 (a b c d : BitVec 64) : qword256 (v4 a b c d) 3 = d := q256_3 d c b a

/-- The window's first 28 lanes' bounds: the four passes' columns 4 to 31. -/
theorem cb_rb : ∀ c, c < 28 → colBound 4 (c + 4) ≤ rb 0 c := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
set_option exponentiation.threshold 2000 in
/-- `reduceHead` from the square's 72 columns `fw` to the loop's first head, holding `low fw`. -/
theorem head_run {s : S} {F N : Addr} {fw nw : Nat → BitVec 64}
    (hrsp : s.vg.gpr .rsp = F + 0#64) (hr13 : s.vg.gpr .r13 = N + 128#64)
    (h15 : ∀ i, i < 4 → lanes s.vg .xmm15 i = 0x1fffffff#64)
    (hF : ∀ c, c % 8 = 0 → c + 8 ≤ 576 → s.vg.mem.readW (F + BitVec.ofNat 64 c) 64 = fw c)
    (hb : ∀ c, c < 72 → (fw (8 * c)).toNat ≤ colBound 4 c)
    (hN : ∀ c, c % 8 = 0 → c + 8 ≤ 320 → s.vg.mem.readW (N + BitVec.ofNat 64 c) 64 = nw c)
    (rF : ∀ c, c + 32 ≤ 576 → InRegions (s.vg.rd ++ s.vg.wr) (F + BitVec.ofNat 64 c) 32)
    (rF8 : ∀ c, c + 8 ≤ 576 → InRegions (s.vg.rd ++ s.vg.wr) (F + BitVec.ofNat 64 c) 8)
    (wF : ∀ c, c + 32 ≤ 576 → InRegions s.vg.wr (F + BitVec.ofNat 64 c) 32)
    (rN : ∀ c, c + 32 ≤ 320 → InRegions (s.vg.rd ++ s.vg.wr) (N + BitVec.ofNat 64 c) 32)
    (rN8 : ∀ c, c + 8 ≤ 320 → InRegions (s.vg.rd ++ s.vg.wr) (N + BitVec.ofNat 64 c) 8)
    (sFN : Apart32 F N 576 320) (hk : ((s.vg.gpr .rcx).toNat * (nw 0).toNat + 1) % 2 ^ 29 = 0)
    (hNl : Limbs nw) (z36 : nw 288 = 0) (z37 : nw 296 = 0) (z38 : nw 304 = 0) (z39 : nw 312 = 0) :
    ∃ u, execBlock I Rind.X86_64.RsazSqr.reduceHead s = some (u, headTr F N) ∧
      Loop u u F N nw (rb 0) (low fw) ∧ Env u F N nw ∧ u.vg.gpr .r14 = 9#64 ∧
      lanes u.vg .xmm7 3 = fw 248 ∧ lanes u.vg .xmm12 0 = qOf (fw 0) (s.vg.gpr .rcx) ∧
      low fw + limbs (fun o => u.vg.mem.readW (F + BitVec.ofNat 64 (288 + o)) 64) 36 * 2 ^ 1044 = limbs fw 72 ∧
      (∀ i < 36, (u.vg.mem.readW (F + BitVec.ofNat 64 (288 + 8 * i)) 64).toNat ≤ hiB i) ∧
      u.vg.gpr .rbx = F + 192#64 ∧
      (∀ r, r ∉ [.rax, .rbx, .rdx, .r9, .r10, .r11, .r12, .r14] → u.vg.gpr r = s.vg.gpr r) ∧
      u.vg.xmm .xmm15 = s.vg.xmm .xmm15 ∧ u.vg.ymmHi .xmm15 = s.vg.ymmHi .xmm15 ∧
      u.vg.rd = s.vg.rd ∧ u.vg.wr = s.vg.wr ∧ u.lo = s.lo ∧
      ∃ v1 v2 : BitVec 256, u.vg.mem = (s.vg.mem.writeW (F + 288#64) v1).writeW (F + 320#64) v2 := by
  obtain ⟨u, hx, hmem, l1_0, l1_1, l1_2, l1_3, l2_0, l2_1, l2_2, l2_3, l3_0, l3_1, l3_2, l3_3, l4_0, l4_1, l4_2, l4_3, l5_0, l5_1, l5_2, l5_3, l6_0, l6_1, l6_2, l6_3, l7_0, l7_1, l7_2, l7_3, l8_0, l8_1, l8_2, l8_3, p0, p1, p2, p3, hrax, hr10, hr11, hr12, hrbx, hr14, fr, x15, h15', rd, wr, lo⟩ :=
    rhead_bv s F N (lanes s.vg) fw nw hrsp hr13 (xmm_lanes s.vg) (ymmHi_lanes s.vg)
      (h15 0 (by decide)) (h15 1 (by decide)) (h15 2 (by decide)) (h15 3 (by decide))
      (fun c h1 h2 => hF c h1 (by omega)) hN (fun c h => rF c (by omega)) (fun c h => rF8 c (by omega))
      (fun c h => wF c (by omega)) rN rN8 (fun x o h1 h2 => sFN x o (by omega) h2)
  have f0 : (fw 0).toNat ≤ 288230443797450625 := (hb 0 (by decide)).trans (by decide +kernel)
  have f8 : (fw 8).toNat ≤ 576460887594901250 := (hb 1 (by decide)).trans (by decide +kernel)
  have f16 : (fw 16).toNat ≤ 864691331392351875 := (hb 2 (by decide)).trans (by decide +kernel)
  have f24 : (fw 24).toNat ≤ 1152921775189802500 := (hb 3 (by decide)).trans (by decide +kernel)
  have n0 : (nw 0).toNat ≤ 536870911 := hNl 0 (by decide) (by decide)
  have n8 : (nw 8).toNat ≤ 536870911 := hNl 8 (by decide) (by decide)
  have n16 : (nw 16).toNat ≤ 536870911 := hNl 16 (by decide) (by decide)
  have n24 : (nw 24).toNat ≤ 536870911 := hNl 24 (by decide) (by decide)
  have e10 := E.toNat_of hr10 (by sq_ok) (by sq_fits)
  have e11 := E.toNat_of hr11 (by sq_ok) (by sq_fits)
  have e12 := E.toNat_of hr12 (by sq_ok) (by sq_fits)
  have mont := E.mont (.leaf (fw 0) 288230443797450625) (s.vg.gpr .rcx) (nw 0) 536870911 hk
  simp only [E.nat] at e10 e11 e12 mont
  have rcx : u.vg.gpr .rcx = s.vg.gpr .rcx := fr .rcx (by simp)
  have hl : ∀ c, c < 28 → lanes u.vg (vreg (c / 4 + 1)) (c % 4) = fw (32 + 8 * c) := by
    intro c hc
    interval_cases c <;> simp only [lanes, vreg, Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMod, Nat.reduceMul,
      l1_0, l1_1, l1_2, l1_3, l2_0, l2_1, l2_2, l2_3, l3_0, l3_1, l3_2, l3_3, l4_0, l4_1, l4_2, l4_3, l5_0, l5_1, l5_2, l5_3, l6_0, l6_1, l6_2, l6_3, l7_0, l7_1, l7_2, l7_3] <;> rfl
  have hq : lanes u.vg .xmm12 0 = qOf (fw 0) (s.vg.gpr .rcx) := by rw [lanes, p0]; rfl
  have q0 : (lanes u.vg .xmm12 0).toNat = (fw 0).toNat * (s.vg.gpr .rcx).toNat % 2 ^ 29 := by
    rw [hq, qOf_toNat]
  have rdN : ∀ c, c % 8 = 0 → c + 8 ≤ 320 → u.vg.mem.readW (N + BitVec.ofNat 64 c) 64 = nw c := by
    intro c h1 h2
    rw [hmem, show F + 320#64 = F + BitVec.ofNat 64 320 from rfl, sFN.rd _ _ 320 c (by norm_num) (by omega),
      show F + 288#64 = F + BitVec.ofNat 64 288 from rfl, sFN.rd _ _ 288 c (by norm_num) (by omega)]
    exact hN c h1 h2
  have env : Env u F N nw :=
    ⟨rdN, by rw [rd, wr]; exact rN, by rw [rd, wr]; exact rN8, by rw [rd, wr]; exact rF, by rw [rd, wr]; exact rF8,
      by rw [wr]; exact wF, sFN, by rw [rcx]; exact hk, z36, z37, z38, z39⟩
  have f320 : (fw 320).toNat ≤ 9223372036854775807 := (hb 40 (by decide)).trans (by decide +kernel)
  refine ⟨u, hx, ⟨(fr .rsp (by simp)).trans hrsp, (fr .r13 (by simp)).trans hr13, ?_, fun _ _ => rfl, ?_, rfl, rfl,
    ?_, ?_, ?_, ?_, ?_, ?_, by decide +kernel, ?_, Or.inl rfl, rfl, rfl, rfl⟩, env, hr14, hl 27 (by decide), hq,
    ?_, ?_, hrbx, fr, x15, h15', rd, wr, lo, _, _, hmem⟩
  · rw [hrax, hr10, rcx]; rfl
  · intro i hi
    interval_cases i <;> simp only [lanes, p0, p1, p2, p3]
  · intro c hc
    by_cases h : c < 28
    · rw [hl c h]
      have := hb (c + 4) (by omega)
      rw [show 8 * (c + 4) = 32 + 8 * c by ring] at this
      exact this.trans (cb_rb c h)
    · have b32 : (fw 256).toNat ≤ colBound 4 32 := hb 32 (by decide)
      have b33 : (fw 264).toNat ≤ colBound 4 33 := hb 33 (by decide)
      have b34 : (fw 272).toNat ≤ colBound 4 34 := hb 34 (by decide)
      have r28 : 536870911 ≤ rb 0 28 := by decide +kernel
      have r29 : 536870911 + colBound 4 32 / 2 ^ 29 ≤ rb 0 29 := by decide +kernel
      have r30 : 536870911 + colBound 4 33 / 2 ^ 29 ≤ rb 0 30 := by decide +kernel
      have r31 : 536870911 + colBound 4 34 / 2 ^ 29 ≤ rb 0 31 := by decide +kernel
      have m (x : BitVec 64) : x.toNat % 2 ^ 29 ≤ 536870911 := by have := Nat.mod_lt x.toNat (show 0 < 2 ^ 29 by norm_num); omega
      have := m (fw 256); have := m (fw 264); have := m (fw 272); have := m (fw 280)
      interval_cases c <;> simp only [lanes, vreg, Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMod, l8_0, l8_1, l8_2, l8_3,
        carried, carried0] <;> omega
  · rw [q0]
    have := Nat.mod_lt ((fw 0).toNat * (s.vg.gpr .rcx).toNat) (show 0 < 2 ^ 29 by norm_num)
    have : rb 0 32 = 536870911 := by decide +kernel
    omega
  · rw [hr10]; exact E.bv_le _ _ (by sq_ok) (by sq_fits) (by simp only [E.ub]; decide +kernel)
  · rw [hr11]; exact E.bv_le _ _ (by sq_ok) (by sq_fits) (by simp only [E.ub]; decide +kernel)
  · rw [hr12]; exact E.bv_le _ _ (by sq_ok) (by sq_fits) (by simp only [E.ub]; decide +kernel)
  · intro c hc
    by_cases h36 : c < 36
    · have := hNl (8 * c) (by omega) (by omega)
      simp only [rb, show ¬36 + c < 36 by omega, show 36 + c < 72 by omega, ite_false, ite_true]
      exact this
    · interval_cases c <;> simp [z36, z37, z38, z39]
  · rw [e10, e11, e12, q0]
    simp only [sform, window, owed, low, limbs, Finset.sum_range_succ, Finset.sum_range_zero, vreg, lanes,
      Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMod, Nat.reduceMul, Nat.zero_add, l1_0, l1_1, l1_2, l1_3, l2_0, l2_1, l2_2, l2_3, l3_0, l3_1, l3_2, l3_3, l4_0, l4_1, l4_2, l4_3, l5_0, l5_1, l5_2, l5_3, l6_0, l6_1, l6_2, l6_3, l7_0, l7_1, l7_2, l7_3, l8_0, l8_1, l8_2, l8_3, leaf_bv, carried, carried0]
    linear_combination mont
  · rw [hmem]
    simp only [low, limbs, Nat.reduceMul, Nat.reduceAdd, Nat.zero_add]
    simp (disch := decide) only [rd_apart, rd_own, Nat.reduceSub, Nat.reduceDiv, v4_0, v4_1, v4_2, v4_3]
    simp (disch := decide) only [hF]
    rw [carried40 _ _ _ _ f320]
    simp only [carried, plain]
    omega
  · intro i hi
    have hc := hb (36 + i) (by omega)
    rw [hmem]
    interval_cases i <;>
      simp (disch := decide) only [Nat.reduceMul, Nat.reduceAdd, rd_apart, rd_own, Nat.reduceSub, Nat.reduceDiv,
        v4_0, v4_1, v4_2, v4_3, hiB, Nat.reduceLT, ↓reduceIte] at hc ⊢ <;>
      (try simp (disch := decide) only [hF])
    -- Columns 36 to 39 carried, 40 with column 39's carry, 41 on as squared.
    iterate 4 exact carried_le _ _ _ _
    · rw [carried40 _ _ _ _ f320]
      exact Nat.add_le_add hc (Nat.div_le_of_le_mul (Nat.le_of_lt (lt_of_lt_of_le (fw 312).isLt (by norm_num))))
    all_goals (try simp only [plain]); exact Nat.le_add_right_of_le hc

end rind.x86_64.rsaz_sqr

/-- info: 'rind.x86_64.rsaz_sqr.head_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.rsaz_sqr.head_run
