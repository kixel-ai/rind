module
public import Rind.Aarch64.BnSqr8xRow
public import Rind.Aarch64.BnSqr8xChunk
@[expose] public section

/-! Doubling the triangular product and adding the diagonal squares. -/

open VG VG.AArch64 Rind.AArch64.BnMulMont rind.aarch64.asm rind.mont
namespace rind.aarch64.bn.sqr
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {p : Args} {u : S} {i j r c : Nat}

def Shift (p : Args) (i : Nat) (u : S) : Prop :=
  Base p u ∧ Saved p u.vg.mem ∧ u.vg.gpr .x1 = ptr p.x (4*i+4) ∧
    u.vg.gpr .x2 = ptr (low p) (8*i) ∧ u.vg.gpr .x27 = bytes (4*(p.k/4-1-i))

theorem shift_head (v : Width p) :
    Flow .sqrOuterBreak .sqrShift (Diagonal p (p.k-8)) (Shift p 0) := by
  apply Flow.block (b := [])
  rintro u ⟨h, sv, _, t, _, a⟩
  have acc := h.access
  have := v.small
  have := v.eight
  have dec : bytes p.k - 32#64 = bytes (4*(p.k/4-1)) := by
    conv => lhs; rw [show p.k = 4*(p.k/4-1+1) by omega]
    exact bytes_sub4 _
  apply ex_of_eq
  · sqr_run [sqrOuterBreak, off3, a, h.sp, v.al, t, h.width, dec]
  · rfl
  · refine ⟨rfl, ?_⟩
    sqr_out [a,t,dec]

theorem shift_step (v : Width p) (hi : i < p.k/4-1) :
    Flow .sqrShift (atLoop .sqrShift .sqrRedHead (i+1) (p.k/4-1)) (Shift p i) (Shift p (i+1)) := by
  apply Flow.block (b := [.branch (decide (i+1 < p.k/4-1))])
  rintro u ⟨h, sv, x, t, n⟩
  have acc := h.access
  have := v.big
  have dec : bytes (4*(p.k/4-1-i)) - 32#64 = bytes (4*(p.k/4-1-(i+1))) := by
    rw [show p.k/4-1-i = p.k/4-1-(i+1)+1 by omega, bytes_sub4]
  apply ex_of_eq
  · sqr_run [sqrShift, x, t, n, dec]
  · rfl
  · refine ⟨nz4_exit (n := .x27) (by omega) (by omega) ?_, ?_⟩
    · four_out [n, dec]
    · sqr_out [x,t,n,dec]

/-- The inverse word saved at frame offset 112. -/
def inverse (p : Args) (s : S) := words s.vg.mem (low p) (2*p.k+14)

/-- The word saved in the frame is a Montgomery inverse for the current modulus. -/
def ValidInverse (p : Args) (s : S) : Prop :=
  (val (words s.vg.mem p.m) p.k * (inverse p s).toNat + 1) % 2^64 = 0

theorem Writes.validInverse {s w : S} (h : Writes p i j s.vg.mem w.vg.mem) (hj : j ≤ 2*p.k)
    (sep : (arr (low p) (2*p.k)).Disjoint (arr p.m p.k)) (inv : ValidInverse p s) : ValidInverse p w := by
  have modulus : val (words w.vg.mem p.m) p.k = val (words s.vg.mem p.m) p.k :=
    val_congr fun _ ht => h.read sep ht
  have saved : inverse p w = inverse p s := h.slot _ (by omega) (by omega)
  unfold ValidInverse
  rw [modulus, saved]
  exact inv

/-- Scratch, modulus and first quotient registers at the start of a row. -/
structure Preload (p : Args) (r : Nat) (s : S) : Prop where
  acc : acc8 s.vg = limbsAt s (low p) r 8
  fac : factor s.vg = limbsAt s p.m 0 8
  lowN : s.vg.gpr .x6 = words s.vg.mem p.m 0
  q : s.vg.gpr .x28 = s.vg.gpr .x4 * s.vg.gpr .x19

/-- Cancellation only needs the inverse in X4. Later rows reload it from the frame. -/
structure RedInput (p : Args) (r : Nat) (s : S) : Prop extends Preload p r s where
  inv : (val (words s.vg.mem p.m) p.k * (s.vg.gpr .x4).toNat + 1) % 2^64 = 0

theorem Preload.input (h : Preload p r u) (saved : u.vg.gpr .x4 = inverse p u)
    (inv : ValidInverse p u) : RedInput p r u :=
  ⟨h, by rw [saved]; exact inv⟩

/-- Simplify loads interleaved with stores above the next reduction window. -/
theorem scratch_read (v : Width p) {m : Mem} {x : W} (hi : i < 2*p.k+16)
    (hj : j < 2*p.k) (ne : i ≠ j) :
    (m.write (ptr (low p) j) 8 x).read (ptr (low p) i) 8 = m.read (ptr (low p) i) 8 := by
  have := v.big
  exact other_slot _ _ _ (by omega) (by omega) ne

theorem modulus_read (v : Width p) (sep : (arr (low p) (2*p.k)).Disjoint (arr p.m p.k))
    {m : Mem} {x : W} (hi : i < p.k) (hj : j < 2*p.k) :
    (m.write (ptr (low p) j) 8 x).read (ptr p.m i) 8 = m.read (ptr p.m i) 8 :=
  (Writes.put v hj x).read sep hi

/-- The final stores of the square and the loads for the first cancellation. -/
structure Started (p : Args) (u w : S) : Prop where
  vec : w.vg.v = u.vg.v
  oth : others w.vg = others u.vg
  writes : Writes p (2*p.k-8) (2*p.k) u.vg.mem w.vg.mem
  zero : w.vg.gpr .x30 = 0
  saved : w.vg.gpr .x4 = inverse p w
  load : (arr (low p) (2*p.k)).Disjoint (arr p.m p.k) → Preload p 0 w

theorem Started.input {w : S} (h : Started p u w)
    (sep : (arr (low p) (2*p.k)).Disjoint (arr p.m p.k)) (inv : ValidInverse p u) :
    RedInput p 0 w :=
  (h.load sep).input h.saved (h.writes.validInverse le_rfl sep inv)

theorem red_head (v : Width p) :
    Effect .sqrRedHead .sqrRed (Shift p (p.k/4-1)) (Red p 0 0) (Started p) := by
  apply Effect.block (b := [])
  rintro u ⟨h, sv, _, t, _⟩
  have acc := h.access
  have := v.small
  have := v.eight
  have m := sv.n.trans (ptr_zero p.m).symm
  apply ex_of_eq
  · sqr_run [sqrRedHead, t, h.fp, v.af, h.sp, v.al, h.width, m]
  · rfl
  · refine ⟨rfl, ?_, rfl, rfl, ?_, rfl, ?_, fun sep => ⟨?_, ?_, ?_, rfl⟩⟩
    · sqr_out [t,m]
    · have idx : 2*p.k-8 = 8*(p.k/4-1) := by omega
      rw [idx]
      conv => arg 3; rw [show 2*p.k = 8*(p.k/4-1)+8 by omega]
      four_out [t,ptr40]
      exact (store_oct v (by omega) _ _ _ _ _ _ _ _ _).1
    · four_out [t,inverse,words]
      simp (disch := omega) only [scratch_read v]
    all_goals
      four_out [t,m,ptr40,limbsAt_oct,words,acc8,factor]
      simp (disch := omega) only [scratch_read v, modulus_read v sep]

theorem square (v : Width p) : Flow .sqrInit .sqrRed (Init p) (Red p 0 0) := by
  have := v.small
  have loop := Flow.loop (fun i => atLoop .sqrShift .sqrRedHead i (p.k/4-1)) (Shift p)
    0 (p.k/4-1) (Nat.zero_le _) (by
      intro i _ hi
      rw [show atLoop .sqrShift .sqrRedHead i (p.k/4-1) = .sqrShift from ite_eq_left hi]
      exact shift_step v hi)
  simp only [atLoop, Nat.lt_irrefl, ↓reduceIte, ite_eq_left (by omega : 0 < p.k/4-1)] at loop
  exact (triangle v).trans ((shift_head v).trans (loop.trans (red_head v).flow))

end rind.aarch64.bn.sqr
