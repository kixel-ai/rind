module
public import Rind.X86_64.RsazMulSpec
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.rsaz

set_option linter.unusedSimpArgs false

namespace rind.x86_64.rsaz_mul

set_option exponentiation.threshold 2088 in
/-- The stores can discard a carry only when the accumulator is at least the radix. -/
theorem no_carry {a b m q v r d : Nat} (hq : q < 2 ^ 1044)
    (hv : v * 2 ^ 1044 = a * b + m * q) (hr : r + 2 ^ 1044 * d = v)
    (h : a * b + m * 2 ^ 1044 < 2 ^ 2088) : r = v := by
  have hv' : v * 2 ^ 1044 < 2 ^ 1044 * 2 ^ 1044 := by
    rw [hv, ← pow_add]
    exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left m hq.le) _) h
  have := Nat.lt_of_mul_lt_mul_right hv'
  omega

/-- The nine stores, viewed as 36 bounded limbs, leave all bytes beyond those limbs alone. -/
structure Normal (s u : S) (R F : Addr) : Prop where
  bnd : ∀ k, k < 36 → (word320 u.vg.mem R (8 * k)).toNat ≤ 536870975
  sum : ∃ d, limbs (word320 u.vg.mem R) 36 + 2 ^ 1044 * d = V0 (lanes s.vg) s.vg.gpr (fwOf s F)
  mem : ∀ y, 288 ≤ (y - R).toNat → u.vg.mem y = s.vg.mem y
  gpr : u.vg.gpr = s.vg.gpr
  rd : u.vg.rd = s.vg.rd
  wr : u.vg.wr = s.vg.wr
  lo : u.lo = s.lo

set_option maxHeartbeats 4000000 in
theorem normalize (s₃ s₄ : S) (A N Bp F R : Addr) (nF : Nat) (rest : List Region)
    (I₉ : Inv s₃ s₄ A N Bp F 9) (ctx : Ctx s₃ A N Bp F nF rest)
    (rR : (⟨R, 320⟩ : Region) ∈ rest) (hR : R.toNat + 320 ≤ 2 ^ 64)
    (rdi4 : s₄.vg.gpr .rdi = R + 128#64) :
    ∃ s₅, execBlock I tailN s₄ = some (s₅, trN R F) ∧ Normal s₄ s₅ R F := by
  have S_wr := ctx.wr
  have n32 := ctx.n32
  have hb := I₉.bnd
  have rF4 : InRegions (s₄.vg.rd ++ s₄.vg.wr) F 32 :=
    ⟨_, List.mem_append_right _ (by rw [I₉.wr, S_wr]; exact List.mem_cons_self), by simp [Region.Contains]; omega⟩
  have wR4 : ∀ c, c + 32 ≤ 288 → InRegions s₄.vg.wr (R + BitVec.ofNat 64 c) 32 := fun c hc => by
    rw [I₉.wr, S_wr]
    exact in_sub ⟨_, List.mem_cons_of_mem _ rR, by simp [Region.Contains]⟩ c 32 (by omega) hR
  have wR40 : InRegions s₄.vg.wr R 32 := by
    rw [I₉.wr, S_wr]; exact in_sub0 (n := 320) ⟨_, List.mem_cons_of_mem _ rR, by simp [Region.Contains]⟩ 32 (by omega)
  obtain ⟨s₅, hx₅, w0, w1, w2, w3, w4, w5, w6, w7, w8, hm5, o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30, o31, o32, o33, o34, o35, ⟨D, hD⟩, g5, rd5, wr5, lo5⟩ :=
    tailN_ok s₄ R F (lanes s₄.vg) (fwOf s₄ F) rdi4 I₉.rsp (xmm_lanes s₄.vg) (ymmHi_lanes s₄.vg) (fun _ _ => rfl)
      (by simp [fwOf]) rF4 wR4 wR40 (I₉.l14 0 (by norm_num)) (I₉.l14 1 (by norm_num)) (I₉.l14 2 (by norm_num))
      (I₉.l14 3 (by norm_num)) (I₉.l15 0 (by norm_num)) (I₉.l15 1 (by norm_num)) (I₉.l15 2 (by norm_num))
      (I₉.l15 3 (by norm_num)) (I₉.l12 1 (by norm_num) (by norm_num)) (I₉.l12 2 (by norm_num) (by norm_num))
      (I₉.l12 3 (by norm_num) (by norm_num)) I₉.r9.symm (bg_r9 := hb.bg_r9) (bf_8 := hb.bf_8) (bf_16 := hb.bf_16) (bf_24 := hb.bf_24) (bx1_0 := hb.bx1_0) (bx1_1 := hb.bx1_1) (bx1_2 := hb.bx1_2) (bx1_3 := hb.bx1_3) (bx2_0 := hb.bx2_0) (bx2_1 := hb.bx2_1) (bx2_2 := hb.bx2_2) (bx2_3 := hb.bx2_3) (bx3_0 := hb.bx3_0) (bx3_1 := hb.bx3_1) (bx3_2 := hb.bx3_2) (bx3_3 := hb.bx3_3) (bx4_0 := hb.bx4_0) (bx4_1 := hb.bx4_1) (bx4_2 := hb.bx4_2) (bx4_3 := hb.bx4_3) (bx5_0 := hb.bx5_0) (bx5_1 := hb.bx5_1) (bx5_2 := hb.bx5_2) (bx5_3 := hb.bx5_3) (bx6_0 := hb.bx6_0) (bx6_1 := hb.bx6_1) (bx6_2 := hb.bx6_2) (bx6_3 := hb.bx6_3) (bx7_0 := hb.bx7_0) (bx7_1 := hb.bx7_1) (bx7_2 := hb.bx7_2) (bx7_3 := hb.bx7_3) (bx8_0 := hb.bx8_0) (bx8_1 := hb.bx8_1) (bx8_2 := hb.bx8_2) (bx8_3 := hb.bx8_3)
  have m5 : s₅.vg.mem = writesRev s₄.vg.mem R [w8, w7, w6, w5, w4, w3, w2, w1, w0] := by rw [hm5, chain_eq]
  have k54 : ∀ y : Addr, 288 ≤ (y - R).toNat → s₅.vg.mem y = s₄.vg.mem y := fun y hy => by
    rw [m5]; exact writesRev_other _ _ _ _ (by norm_num) (by simpa using hy)
  have wo : ∀ k, k < 36 → word320 s₅.vg.mem R (8 * k) =
      qword256 ([w8, w7, w6, w5, w4, w3, w2, w1, w0].reverse.getD (k / 4) 0) (k % 4) := by
    intro k hk
    rw [word320, ite_eq_left (by omega), m5, writesRev_read _ _ _ (by norm_num) k (by simp; omega)]
  refine ⟨s₅, hx₅, fun k hk => ?_, ⟨D, ?_⟩, k54, g5, rd5, wr5, lo5⟩
  · rw [wo k hk]
    interval_cases k
    exacts [o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30, o31, o32, o33, o34, o35]
  · rw [← hD, limbs_congr (g := fun c => qword256 ([w0, w1, w2, w3, w4, w5, w6, w7, w8].getD (c / 8 / 4) 0)
      (c / 8 % 4)) 36 (fun k hk => by rw [wo k hk]; simp only [Nat.mul_div_cancel_left k (by norm_num : 0 < 8)]; rfl)]
    simp only [limbs, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, List.getD_cons_succ, List.getD_cons_zero,
      pow_zero, mul_one, zero_add]

end rind.x86_64.rsaz_mul
