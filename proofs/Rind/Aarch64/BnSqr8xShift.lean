module
public import Rind.Aarch64.BnSqr8xRow
public import Rind.Aarch64.BnSqr8xPipeline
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
    Effect .sqrOuterBreak .sqrShift (Diagonal p (p.k-8)) (Shift p 0)
      (Carries (α := Origin p) (fun d => d.Cross (p.k-8)) (fun d => d.Shifting 0)) := by
  apply Effect.block (b := [])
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
  · refine ⟨rfl, ?_, fun d hd => ?_⟩
    · sqr_out [a,t,dec]
    have src := hd.1.2
    have zero := hd.2.2.1
    unfold Origin.Source words at src
    unfold words at zero
    have idx : 2*(p.k-8)+8 = 2*p.k-8 := by omega
    refine hd.beginShift v ?_ rfl rfl ?_ ?_ ?_
    · conv => arg 3; rw [show 2*p.k = 2*p.k-8+8 by omega]
      four_out [t,ptr40,ptr56,← idx]
      exact (store_oct v (by omega) _ _ _ _ _ _ _ _ _).1
    · rw [limbsAt_seven]
      four_out [t,ptr40,ptr56,← idx,words,diagonalHigh]
      simp (disch := omega) only [scratch_read v, rind.asm.read_write8]
    · constructor
      all_goals
        four_out [t,a,h.sp,ptr40,ptr56,← idx,scratch,words,twice]
        simp (disch := omega) only [scratch_read v,src]
    · four_out [t,a,h.sp,ptr40,ptr56,← idx,Pair,scratch,words]
      simp (disch := omega) only [scratch_read v,src,zero]
      exact pair_start ..

theorem shift_step (v : Width p) (hi : i < p.k/4-1) :
    Effect .sqrShift (atLoop .sqrShift .sqrRedHead (i+1) (p.k/4-1)) (Shift p i) (Shift p (i+1))
      (Carries (α := Origin p) (fun d => d.Shifting i) (fun d => d.Shifting (i+1))) := by
  apply Effect.block (b := [.branch (decide (i+1 < p.k/4-1))])
  rintro u ⟨h, sv, x, t, n⟩
  have acc := h.access
  have := v.big
  have dec : bytes (4*(p.k/4-1-i)) - 32#64 = bytes (4*(p.k/4-1-(i+1))) := by
    rw [show p.k/4-1-i = p.k/4-1-(i+1)+1 by omega, bytes_sub4]
  apply ex_of_eq
  · sqr_run [sqrShift, x, t, n, dec]
  · rfl
  · refine ⟨nz4_exit (n := .x27) (by omega) (by omega) ?_, ?_, ?_⟩
    · four_out [n, dec]
    · sqr_out [x,t,n,dec]
    · intro d hd
      have src := hd.1.2
      unfold Origin.Source words at src
      obtain ⟨lo,high,b,c,l,m,o,q⟩ := hd.2.1
      simp only [scratch,words,twice] at l m o q
      refine hd.step (by omega) ?_ rfl rfl ?_ ?_ ?_
      · four_out [t,ptr40,ptr56]
        exact (store_oct v (by omega) _ _ _ _ _ _ _ _ _).1
      · constructor
        all_goals four_out [scratch,words,twice,x,t,ptr40,ptr56,ptr72,ptr104,Nat.mul_succ 8 i,Nat.mul_succ 4 i]
        all_goals simp (disch := omega) only [scratch_read v,src,d.readX]
      · four_out [t,ptr40,ptr56,limbsAt,chunk,finishSix,twice,scratch,words,lo,high,b,c,l,m,o,q]
        simp (disch := omega) only [scratch_read v]
        exact (store_oct v (by omega) _ _ _ _ _ _ _ _ _).2
      · four_out [t,x,ptr40,ptr56,ptr72,ptr104,Pair,chunk,finishSix,twice,scratch,words,
          lo,high,b,c,l,m,o,q,Nat.mul_succ 4 i,Nat.mul_succ 8 i]
        simp (disch := omega) only [scratch_read v,src,d.readX]
        exact pair_next ..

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
  out : ∀ a, Ready p (p.k/4-1) a u →
    limbsAt w (low p) (8*(p.k/4-1)) 8 = (chunk p u (p.k/4-1) a 0).1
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
  · refine ⟨rfl, ?_, rfl, rfl, ?_, rfl, ?_, ?_, fun sep => ⟨?_, ?_, ?_, rfl⟩⟩
    · sqr_out [t,m]
    · have idx : 2*p.k-8 = 8*(p.k/4-1) := by omega
      rw [idx]
      conv => arg 3; rw [show 2*p.k = 8*(p.k/4-1)+8 by omega]
      four_out [t,ptr40]
      exact (store_oct v (by omega) _ _ _ _ _ _ _ _ _).1
    · four_out [t,inverse,words]
      simp (disch := omega) only [scratch_read v]
    · rintro a ⟨lo,high,b,c,l,g,o,q⟩
      simp only [scratch,words,twice] at l g o q
      four_out [t,ptr40,ptr56,limbsAt,chunk,finishSix,scratch,words,lo,high,b,c,l,g,o,q]
      refine Eq.trans (store_oct (i := 8*(p.k/4-1)) v (by omega) _ _ _ _ _ _ _ _ _).2 ?_
      rw [show 0#64 = (0 : W) from rfl, twice_zero]
      rfl
    all_goals
      four_out [t,m,ptr40,limbsAt_oct,words,acc8,factor]
      simp (disch := omega) only [scratch_read v, modulus_read v sep]

theorem square (v : Width p) :
    Effect .sqrInit .sqrRedHead (Init p) (Shift p (p.k/4-1))
      (Carries (α := Origin p) (fun d => d.LoadedInverse (2*p.k-8)) (fun d => d.Shifting (p.k/4-1))) := by
  have := v.small
  have loop := passes (fun i => atLoop .sqrShift .sqrRedHead i (p.k/4-1)) (Shift p)
    (fun i (d : Origin p) => d.Shifting i) (p.k/4-1) (by
      intro i hi
      rw [show atLoop .sqrShift .sqrRedHead i (p.k/4-1) = .sqrShift from ite_eq_left hi]
      exact shift_step v hi)
  simp only [atLoop, Nat.lt_irrefl, ↓reduceIte, ite_eq_left (by omega : 0 < p.k/4-1)] at loop
  exact chain (triangle v) (chain (shift_head v) loop)

end rind.aarch64.bn.sqr
