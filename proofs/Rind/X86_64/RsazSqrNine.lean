module
public import Rind.X86_64.RsazSqrTrack
public import Rind.X86_64.RsazMulPass
@[expose] public section

/-!
# The reduction loop's nine iterations

`nine` runs `reduceBody` nine times from the loop's head, each iteration
at its row of `rb` (`iter`). The eighth's capped sum comes from `cap7`,
whose column-31 slot the first seven bound (`slot_lane`, `slot_r12`) from
the square's column 31 and the first digit.
-/

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.rsaz

namespace rind.x86_64.rsaz_sqr

/-- The loop's trace after `n + 1` iterations: each body's addresses, then the branch. -/
def loopTr (F N : Addr) : Nat → List Leak
  | 0 => bodyTr F N ++ [.branch false]
  | n + 1 => bodyTr F N ++ .branch true :: loopTr F N n

/-- Column 31's slot moves down a register: plus the pending digit's product and three more. -/
theorem slot_lane {s s' : S} {nw : Nat → BitVec 64} {b : Nat → Nat} (hN : Limbs nw)
    (n : ∀ o, o < 42 → (outLane s'.vg o).toNat = E.nat (bodyAt s nw b o)) (o : Nat) (ho : o < 28) :
    (lanes s'.vg (vreg (o / 4 + 1)) (o % 4)).toNat ≤ (lanes s.vg (vreg ((o + 4) / 4 + 1)) ((o + 4) % 4)).toNat +
      (lanes s.vg .xmm12 0).toNat * 536870911 + 3 * (536870911 * 536870911) := by
  have h1 : outLane s'.vg o = lanes s'.vg (vreg (o / 4 + 1)) (o % 4) := by simp [outLane, show o < 32 by omega]
  rw [← h1, n o (by omega)]
  exact lane_out _ _ _ _ _ _ _ hN o ho

/-- Column 31's slot moves from lane 3 to `r12`: plus the pending digit's product and four more. -/
theorem slot_r12 {s s' : S} {nw : Nat → BitVec 64} {b : Nat → Nat} (hN : Limbs nw)
    (n : ∀ o, o < 42 → (outLane s'.vg o).toNat = E.nat (bodyAt s nw b o)) :
    (s'.vg.gpr .r12).toNat ≤ (lanes s.vg .xmm1 3).toNat + (lanes s.vg .xmm12 0).toNat * 536870911 +
      4 * (536870911 * 536870911) := by
  have h1 : outLane s'.vg 40 = s'.vg.gpr .r12 := by simp [outLane]
  rw [← h1, n 40 (by decide)]
  exact r12_out _ _ _ _ _ _ _ hN

theorem Loop.digit {s0 s : S} {F N : Addr} {nw : Nat → BitVec 64} {b : Nat → Nat} {A : Nat}
    (h : Loop s0 s F N nw b A) : (lanes s.vg .xmm12 0).toNat ≤ 536870911 := by
  have := h.bp; have := h.pd; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- Nine iterations from the loop's head: the reduced value loses 36 digits. Column 31 of the square, in
window lane 27 (`xmm7`'s lane 3), is at most `2 a₀ B + 30 B²`, and the first digit `q₀` makes column 0's
`a₀² + q₀ n₀` a multiple of `2^29`. -/
theorem nine {s0 s : S} {F N : Addr} {nw : Nat → BitVec 64} {A : Nat}
    (h : Loop s0 s F N nw (rb 0) A) (e : Env s0 F N nw) (hN : Limbs nw) (hr14 : s.vg.gpr .r14 = 9#64)
    (a0 Z : Nat) (ha0 : a0 ≤ 536870975) (hZ0 : (lanes s.vg .xmm7 3).toNat = Z)
    (hZ : Z ≤ 2 * (a0 * 536870975) + 30 * (536870975 * 536870975))
    (hmod : (a0 * a0 + (lanes s.vg .xmm12 0).toNat * (nw 0).toNat) % 2 ^ 29 = 0) :
    ∃ s', Exec I (.loop (.block Rind.X86_64.RsazSqr.reduceBody) (.vg .ne)) s (loopTr F N 8) s' ∧
      Loop s0 s' F N nw (rb 9) (vform fun o => (outLane s'.vg o).toNat) ∧
      Reduced (limbs nw 36) 36 A (vform fun o => (outLane s'.vg o).toNat) ∧
      (∀ i, 1 ≤ i → i < 4 → lanes s'.vg .xmm9 i = 0) ∧
      (∀ o, o < 42 → (outLane s'.vg o).toNat ≤ (bodyB (rb 8) o).ub) := by
  have q0 := h.digit
  obtain ⟨s1, x1, r1, n1, u1, h1, d1⟩ := iter h e (fit 0 (by decide)) (capS h (cap_fits 0 (by decide) (by decide)))
    hr14 (by decide) (by decide)
  obtain ⟨s2, x2, r2, n2, u2, h2, d2⟩ := iter h1 e (fit 1 (by decide)) (capS h1 (cap_fits 1 (by decide) (by decide)))
    r1.r14 (by decide) (by decide)
  obtain ⟨s3, x3, r3, n3, u3, h3, d3⟩ := iter h2 e (fit 2 (by decide)) (capS h2 (cap_fits 2 (by decide) (by decide)))
    r2.r14 (by decide) (by decide)
  obtain ⟨s4, x4, r4, n4, u4, h4, d4⟩ := iter h3 e (fit 3 (by decide)) (capS h3 (cap_fits 3 (by decide) (by decide)))
    r3.r14 (by decide) (by decide)
  obtain ⟨s5, x5, r5, n5, u5, h5, d5⟩ := iter h4 e (fit 4 (by decide)) (capS h4 (cap_fits 4 (by decide) (by decide)))
    r4.r14 (by decide) (by decide)
  obtain ⟨s6, x6, r6, n6, u6, h6, d6⟩ := iter h5 e (fit 5 (by decide)) (capS h5 (cap_fits 5 (by decide) (by decide)))
    r5.r14 (by decide) (by decide)
  obtain ⟨s7, x7, r7, n7, u7, h7, d7⟩ := iter h6 e (fit 6 (by decide)) (capS h6 (cap_fits 6 (by decide) (by decide)))
    r6.r14 (by decide) (by decide)
  -- Column 31's slot, from lane 27 down to `r12`.
  have t1 := slot_lane hN n1 23 (by decide)
  have t2 := slot_lane hN n2 19 (by decide)
  have t3 := slot_lane hN n3 15 (by decide)
  have t4 := slot_lane hN n4 11 (by decide)
  have t5 := slot_lane hN n5 7 (by decide)
  have t6 := slot_lane hN n6 3 (by decide)
  have t7 := slot_r12 hN n7
  simp only [vreg, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod] at t1 t2 t3 t4 t5 t6
  have p1 := h1.digit; have p2 := h2.digit; have p3 := h3.digit
  have p4 := h4.digit; have p5 := h5.digit; have p6 := h6.digit
  have hS7 := cap7 (lanes s7.vg) nw (s7.vg.gpr .r10) (s7.vg.gpr .r11) (s7.vg.gpr .r12) (s7.vg.gpr .rcx) hN
    h7.b10 h7.b11 (capE_ok _ _ _ _ _ _ _ h7.b10 h7.b11 h7.b12 h7.bN) a0 _ Z ha0 q0 hZ hmod (by omega)
  obtain ⟨s8, x8, r8, n8, u8, h8, d8⟩ := iter h7 e (fit 7 (by decide)) hS7 r7.r14 (by decide) (by decide)
  obtain ⟨s9, x9, r9, n9, u9, h9, d9⟩ := iter h8 e (fit 8 (by decide)) (capS h8 (cap_fits 8 (by decide) (by decide)))
    r8.r14 (by decide) (by decide)
  refine ⟨s9, ?_, h9, (((((((d1.append d2).append d3).append d4).append d5).append d6).append d7).append d8).append d9,
    r9.x9, u9⟩
  exact Exec.loopNext (Exec.block x1) (rsaz_mul.eval_ne' r1.zf)
    (Exec.loopNext (Exec.block x2) (rsaz_mul.eval_ne' r2.zf)
    (Exec.loopNext (Exec.block x3) (rsaz_mul.eval_ne' r3.zf)
    (Exec.loopNext (Exec.block x4) (rsaz_mul.eval_ne' r4.zf)
    (Exec.loopNext (Exec.block x5) (rsaz_mul.eval_ne' r5.zf)
    (Exec.loopNext (Exec.block x6) (rsaz_mul.eval_ne' r6.zf)
    (Exec.loopNext (Exec.block x7) (rsaz_mul.eval_ne' r7.zf)
    (Exec.loopNext (Exec.block x8) (rsaz_mul.eval_ne' r8.zf)
    (Exec.loopExit (Exec.block x9) (rsaz_mul.eval_ne' r9.zf)))))))))

end rind.x86_64.rsaz_sqr

/-- info: 'rind.x86_64.rsaz_sqr.nine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.rsaz_sqr.nine
