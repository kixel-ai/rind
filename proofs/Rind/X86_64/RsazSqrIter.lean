module
public import Rind.X86_64.RsazSqrLoop
public import Rind.X86_64.RsazSqrRedBounds
@[expose] public section

/-!
# One iteration of the reduction loop, at its tabulated bounds

`Fit b b'` is what an iteration needs of its leaf bounds `b` and leaves
within `b'`, computed on the bounds alone (`bodyB`), so `decide` checks it
for each row of `rb`. `iter` then runs one iteration from the loop's head
to the next, given the capped sum's value: `capS` gives it wherever the
capped sum fits, every iteration but the eighth.
-/

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.rsaz

namespace rind.x86_64.rsaz_sqr

/-- An iteration from leaf bounds `b` keeps every output exact and within `b'`. -/
def Fit (b b' : Nat → Nat) : Prop :=
  (∀ o, o < 42 → (bodyB b o).fits = true) ∧ (∀ o, o < 32 → (bodyB b o).ub ≤ b' o) ∧
    (bodyB b 37).ub ≤ b' 32 ∧ (bodyB b 38).ub ≤ b' 33 ∧ (bodyB b 39).ub ≤ b' 34 ∧ (bodyB b 40).ub ≤ b' 35 ∧
    (∀ c, c < 40 → b (36 + c) ≤ b' (36 + c)) ∧ b' 32 < 2 ^ 29 ∧ 18446744073709551615 ≤ b 76

theorem fit : ∀ j, j < 9 → Fit (rb j) (rb (j + 1)) := by unfold Fit; decide +kernel

theorem cap_fits : ∀ j, j < 9 → j ≠ 7 → (capB (rb j)).fits = true := by decide +kernel

theorem bodyAt_fits {s : S} {nw : Nat → BitVec 64} {b b' : Nat → Nat} (f : Fit b b') (o : Nat) (ho : o < 42) :
    (bodyAt s nw b o).fits = true := by
  rw [← E.shape_fits, bodyE_shape _ _ _ _ _ _ _ o ho, E.shape_fits]; exact f.1 o ho

theorem bodyAt_ub {s : S} {nw : Nat → BitVec 64} {b : Nat → Nat} (o : Nat) (ho : o < 42) :
    (bodyAt s nw b o).ub = (bodyB b o).ub := by
  rw [← E.shape_ub, bodyE_shape _ _ _ _ _ _ _ o ho, E.shape_ub]

/-- The capped sum's value, where its bounds show it fits. -/
theorem capS {s0 s : S} {F N : Addr} {nw : Nat → BitVec 64} {b : Nat → Nat} {A : Nat}
    (h : Loop s0 s F N nw b A) (f : (capB b).fits = true) :
    (E.bv (capAt s nw b)).toNat = E.nat (capAt s nw b) :=
  E.toNat_bv _ (capE_ok _ _ _ _ _ _ b h.b10 h.b11 h.b12 h.bN)
    (by rw [← E.shape_fits, capE_shape, E.shape_fits]; exact f)

set_option maxHeartbeats 1000000 in
/-- One iteration from the loop's head, with bounds `b`, to the next, with bounds `b'`. -/
theorem iter {s0 s : S} {F N : Addr} {nw : Nat → BitVec 64} {b b' : Nat → Nat} {A c : Nat}
    (h : Loop s0 s F N nw b A) (e : Env s0 F N nw) (f : Fit b b')
    (hS : (E.bv (capAt s nw b)).toNat = E.nat (capAt s nw b))
    (hr14 : s.vg.gpr .r14 = BitVec.ofNat 64 c) (hc1 : 1 ≤ c) (hc9 : c ≤ 9) :
    ∃ s', execBlock I Rind.X86_64.RsazSqr.reduceBody s = some (s', bodyTr F N) ∧ Ran s s' F N nw b c ∧
      (∀ o, o < 42 → (outLane s'.vg o).toNat = E.nat (bodyAt s nw b o)) ∧
      (∀ o, o < 42 → (outLane s'.vg o).toNat ≤ (bodyB b o).ub) ∧
      Loop s0 s' F N nw b' (vform fun o => (outLane s'.vg o).toNat) ∧
      Reduced (limbs nw 36) 4 A (vform fun o => (outLane s'.vg o).toNat) := by
  obtain ⟨s', hx, r⟩ := rbody_run h e c hr14 hc1 hc9
  have ok := bodyE_ok (lanes s.vg) nw (s.vg.gpr .r10) (s.vg.gpr .r11) (s.vg.gpr .r12) (s.vg.gpr .rcx) b
    h.bl h.bp h.b10 h.b11 h.b12 h.bN f.2.2.2.2.2.2.2.2
  have hn (o : Nat) (ho : o < 42) : (outLane s'.vg o).toNat = E.nat (bodyAt s nw b o) :=
    E.toNat_of (r.out o ho) (ok o ho) (bodyAt_fits f o ho)
  have hb (o : Nat) (ho : o < 42) (B : Nat) (hB : (bodyB b o).ub ≤ B) : (outLane s'.vg o).toNat ≤ B := by
    rw [r.out o ho]
    exact E.bv_le _ _ (ok o ho) (bodyAt_fits f o ho) (by rw [bodyAt_ub o ho]; exact hB)
  obtain ⟨-, fu, f37, f38, f39, f40, fN, pd, -⟩ := f
  exact ⟨s', hx, r, hn, fun o ho => hb o ho _ le_rfl, rbody_step h e r hS (fun o ho => hn o (by omega))
    (fun o ho => hb o (by omega) _ (fu o ho)) (hb 37 (by decide) _ f37) (hb 38 (by decide) _ f38)
    (hb 39 (by decide) _ f39) (hb 40 (by decide) _ f40) fN pd⟩

end rind.x86_64.rsaz_sqr

/-- info: 'rind.x86_64.rsaz_sqr.iter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.rsaz_sqr.iter

/-- info: 'rind.x86_64.rsaz_sqr.fit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.rsaz_sqr.fit
