module
public import Rind.Aarch64.BnSqr8xAccum
@[expose] public section

/-! The triangular product visits one eight-limb row at a time. -/

open VG VG.AArch64 Rind.AArch64.BnMulMont rind.aarch64.asm rind.mont
namespace rind.aarch64.bn.sqr
set_option linter.unusedSimpArgs false
set_option exponentiation.threshold 512
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {p : Args} {u : S} {i j r c : Nat}

def Outer (p : Args) (r : Nat) (u : S) : Prop :=
  Base p u ∧ Saved p u.vg.mem ∧ u.vg.gpr .x1 = ptr p.x (r+8) ∧
    u.vg.gpr .x2 = ptr (low p) (2*r) ∧ u.vg.gpr .x3 = ptr p.x p.k

def Init (p : Args) (u : S) : Prop :=
  Base p u ∧ Saved p u.vg.mem ∧ u.vg.gpr .x1 = ptr p.x 0

private theorem initial {w : S} {d : Origin p} (v : Width p) (h : d.LoadedInverse (2*p.k-8) u)
    (mem : w.vg.mem = u.vg.mem.write (ptr (low p) (2*p.k+14)) 8 (u.vg.gpr .x4))
    (vec : w.vg.v = u.vg.v) (oth : others w.vg = others u.vg)
    (xs : inputs w.vg = inputs u.vg) (lo : w.vg.gpr .x19 = 0) (acc : acc8 w.vg = 0) :
    d.Pending 0 w := by
  obtain ⟨vec',oth',keep,key,src,inp,z⟩ := h
  have := v.small
  refine ⟨⟨⟨vec.trans vec', oth.trans oth', ?_, ?_⟩, ?_⟩, xs.trans inp, lo, ?_⟩
  · rw [mem]; exact Protected.store v (by omega) keep
  · unfold inverse; rw [mem]; exact (rind.asm.read_write8 ..).trans key
  · intro i hi
    rw [mem]; exact (d.readX hi (by omega)).trans (src _ hi)
  · rw [show 2*p.k-8 = p.k-8+p.k by omega, limbsAt_add] at z
    have zero : limbsAt w (low p) 8 (p.k-8) = limbsAt u (low p) 8 (p.k-8) := by
      unfold limbsAt; rw [mem]
      have := v.big
      exact val_congr fun _ _ => other_slot _ _ _ (by omega) (by omega) (by omega)
    have z' : limbsAt w (low p) 8 (p.k-8) = 0 := by omega
    have xx : high (p.a d.s) 0 = p.a d.s := by funext i; simp [high]
    simp only [Origin.Sum, Nat.mul_zero, Nat.zero_add, Nat.sub_zero, acc, z', squares,
      show limbsAt w (low p) 0 0 = 0 from rfl, xx, Nat.pow_zero, Nat.one_mul]

theorem init (v : Width p) : Effect .sqrInit .sqrOuter (Init p) (Outer p 0)
      (Carries (α := Origin p) (fun d => d.LoadedInverse (2*p.k-8)) (fun d => d.Pending 0)) := by
  apply Effect.block (b := [])
  rintro u ⟨h, sv, x⟩
  have acc := h.access
  apply ex_of_eq
  · sqr_run [sqrInit, h.fp, h.sp, h.width, x, v.af]
  · rfl
  · refine ⟨rfl, ?_, fun d hd => ?_⟩
    · sqr_out [x]
    refine initial v hd ?_ rfl rfl rfl rfl rfl
    four_out [h.fp,ptr112]

def Diagonal (p : Args) (r : Nat) (u : S) : Prop :=
  Base p u ∧ Saved p u.vg.mem ∧ u.vg.gpr .x1 = ptr p.x (r+8) ∧
    u.vg.gpr .x2 = ptr (low p) (2*r+8) ∧ u.vg.gpr .x3 = ptr p.x p.k ∧
    u.vg.gpr .x14 = ptr p.x 0

theorem diagonal (v : Width p) (hr : r+8 ≤ p.k) :
    Effect .sqrOuter (if r+8 = p.k then .sqrOuterBreak else .sqrMulHead) (Outer p r) (Diagonal p r)
      (Carries (α := Origin p) (fun d => d.Pending r) (fun d => d.Cross r)) := by
  apply Effect.block (b := [.branch (decide (r+8 = p.k))])
  rintro u ⟨h, sv, x, t, e⟩
  have acc := h.access
  have big := v.big
  apply ex_of_eq
  · sqr_run [sqrOuter, x, t, e, h.width]
  · rfl
  · refine ⟨?_, ?_, ?_⟩
    · refine test_zero (n := .x27) big hr ?_
      four_out [e,x]; exact ptr_diff _ hr
    · sqr_out [x,t,e,ptr_rewind0]
    · intro d hd
      refine hd.diagonal hr ?_ rfl rfl rfl ?_ ?_
      · four_out [t,ptr40,ptr56]
        exact (store_oct v (by omega) _ _ _ _ _ _ _ _ _).1
      · four_out [t,ptr40,ptr56,words]
        simp (disch := omega) only [scratch_read v]
        exact rind.asm.read_write8 ..
      · four_out [t,ptr40,ptr56,limbsAt]
        refine ⟨_,_,_,_,_,_,_,_, (store_oct v (by omega) _ _ _ _ _ _ _ _ _).2, ?_⟩
        simp only [triangular,inputs,incoming,column,sweep,adcV,bit,mulHi_def,mulHi_def',
          Bool.toNat_false,BitVec.ofNat_eq_ofNat,BitVec.add_zero]

abbrev Mul (p : Args) := Stream p p.x p.x

theorem mul_head (hr : r+16 ≤ p.k) :
    Effect .sqrMulHead .sqrMul (Diagonal p r) (Mul p r (r+8) 0)
      (fun u w => u.vg.gpr .x6 = words u.vg.mem p.x r →
        Loaded p p.x p.x r (r+8) (diagonalHigh u.vg) u w) := by
  apply Effect.block (b := [])
  rintro u ⟨h, sv, x, t, e, _⟩
  have acc := h.access
  apply ex_of_eq
  · sqr_run [sqrMulHead, x, t]
  · rfl
  · refine ⟨rfl, ?_, fun first => ⟨⟨rfl,rfl,rfl⟩, rfl, ?_, ?_, ?_⟩⟩
    · sqr_out [x,t,e]
    · four_out [first]
    · rw [limbsAt_oct]
      four_out [factor, words]
    · rw [show r+(r+8) = 2*r+8 by omega, limbsAt_oct]
      four_out [window, acc8, diagonalHigh, words]
      exact oct_add _ _ _ _ _ _ _ 0 _ _ _ _ _ _ _ _ false

theorem mul_test (v : Width p) (hc : c+8 ≤ p.k) :
    Effect .sqrTestBreak (if c+8 = p.k then .sqrBreak else .sqrMulNext)
      (Mul p r c 8) (Mul p r c 8) Checked := by
  apply Effect.block (b := [.branch (decide (c+8 = p.k))])
  rintro u ⟨h, sv, a, x, t, e, n⟩
  have big := v.big
  apply ex_of_eq
  · sqr_run [sqrTestBreak, x, e]
  · rfl
  · refine ⟨?_, ⟨⟨h.access,h.fp,h.sp,h.width⟩, sv, a, x, t, e, n⟩, ⟨⟨rfl,rfl,rfl⟩, rfl, rfl⟩⟩
    simp only [piece, Exit.next, CondCode.holds, zf_flagsAdd, Option.map_some,
      ptr_eq p.x (by omega : c+8 < 2^59) (by omega : p.k < 2^59), decide_eq_true_eq]

theorem back (a : Addr) (r : Nat) : ptr a (r+8) - 64#64 = ptr a r := by
  rw [← ptr64, BitVec.add_sub_cancel]

theorem mul_next (hr : r+8 < p.k) (hc : c+16 ≤ p.k) :
    Effect .sqrMulNext .sqrMul (Mul p r c 8) (Mul p r (c+8) 0)
      (fun u => Loaded p p.x p.x r (c+8) (acc8 u.vg) u) := by
  apply Effect.block (b := [])
  rintro u ⟨h, sv, a, x, t, e, _⟩
  have acc := h.access
  apply ex_of_eq
  · sqr_run [sqrMulNext, x, t, a, back]
  · rfl
  · refine ⟨rfl, ?_, ⟨⟨rfl,rfl,rfl⟩, rfl, ?_, ?_, ?_⟩⟩
    · sqr_out [x,t,a,e]
    · four_out [words]
    · rw [limbsAt_oct]
      four_out [factor, words]
    · rw [← Nat.add_assoc, limbsAt_oct]
      four_out [window, acc8, words]
      exact oct_add _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ false

/-- Multiply the chunk at r by every later chunk, adding the old scratch
words and the high half of the within-chunk triangle. -/
theorem mul_row (v : Width p) (hr : r+16 ≤ p.k) (hm : r%8 = 0) :
    Effect .sqrMulHead .sqrBreak (Diagonal p r) (Mul p r (p.k-8) 8)
      (fun s w => s.vg.gpr .x6 = words s.vg.mem p.x r →
        Row p p.x p.x r (r+8) p.k (diagonalHigh s.vg) s w) := by
  obtain ⟨t, head⟩ := mul_head hr
  obtain ⟨ts, run⟩ := products (Q := fun c => Mul p r c 8) (i := r+8) (l := .sqrMul)
    (test := .sqrTestBreak) (exit := .sqrBreak) (next := .sqrMulNext) (a := p.x) (b := p.x) (r := r)
    v (by omega) (by omega) (by omega) rfl (.inl ⟨rfl, by omega⟩)
    (fun _ _ hc => mul_test v hc) (fun _ _ hc => mul_next (by omega) hc)
  refine ⟨t ++ ts, fun s hs => ?_⟩
  obtain ⟨u, hu, q, loaded⟩ := head s hs
  obtain ⟨w, hw, ctrl, row⟩ := run u q
  exact ⟨w, hu.trans hw, ctrl, fun first => row s _ (loaded first) (oct_lt ..)⟩

def Reload (p : Args) (r : Nat) (u : S) : Prop :=
  Base p u ∧ Saved p u.vg.mem ∧ u.vg.gpr .x1 = ptr p.x (r+16) ∧
    u.vg.gpr .x2 = ptr (low p) (r+p.k) ∧ u.vg.gpr .x3 = ptr p.x p.k ∧
    u.vg.gpr .x15 = ptr (low p) (2*r+16)

theorem row_end (v : Width p) (hr : r+16 ≤ p.k) :
    Effect .sqrBreak (if r+16 = p.k then .sqrOuter else .sqrOuterNext)
      (Mul p r (p.k-8) 8) (Reload p r)
      (Carries (α := Origin p) (fun d => d.Complete r) (fun d => d.Next r)) := by
  apply Effect.block (b := [.branch (decide (r+16 = p.k))])
  rintro u ⟨h, sv, a, _, t, e, _⟩
  have acc := h.access
  rw [show r+(p.k-8)+8 = r+p.k by omega] at t
  have diff := ptr_diff p.x hr
  have sub : ptr (low p) (r+p.k) - bytes (p.k-(r+16)) = ptr (low p) (2*r+16) := by
    rw [ptr_sub _ (by omega), show r+p.k-(p.k-(r+16)) = 2*r+16 by omega]
  apply ex_of_eq
  · sqr_run [sqrBreak, a, e, t, diff, sub]
  · rfl
  · refine ⟨test_zero (n := .x14) v.big hr ?_, ?_, ?_⟩
    · four_out [a, e, diff]
    · sqr_out [a,e,t,diff,sub]
    · intro d hd
      refine ⟨hd, ?_⟩
      four_out [a,inputs,eight,words]
      have src := hd.1.2
      unfold Origin.Source words at src
      simp (disch := omega) only [src]

theorem reload (v : Width p) (hr : r+24 ≤ p.k) :
    Effect .sqrOuterNext .sqrOuter (Reload p r) (Outer p (r+8))
      (Carries (α := Origin p) (fun d => d.Next r) (fun d => d.Pending (r+8))) := by
  apply Effect.block (b := [])
  rintro u ⟨h, sv, x, t, e, a⟩
  have acc := h.access
  apply ex_of_eq
  · sqr_run [sqrOuterNext, t, a]
  · rfl
  · refine ⟨rfl, ?_, fun d hd => ?_⟩
    · sqr_out [x,t,e,a]
    refine hd.reload hr ?_ rfl rfl rfl ?_ ?_
    all_goals four_out [t,a,ptr40,ptr56]
    · exact (store_oct v (by omega) _ _ _ _ _ _ _ _ _).1
    · four_out [acc8,limbsAt,t,ptr40,ptr56]
      exact (store_oct v (by omega) _ _ _ _ _ _ _ _ _).2
    · rw [limbsAt_oct]
      four_out [acc8,t,a,ptr40,ptr56,words]
      simp (disch := omega) only [scratch_read v]

theorem triangle (v : Width p) :
    Effect .sqrInit .sqrOuterBreak (Init p) (Diagonal p (p.k-8))
      (Carries (α := Origin p) (fun d => d.LoadedInverse (2*p.k-8)) (fun d => d.Cross (p.k-8))) := by
  have := v.small
  have := v.eight
  have rows : Effect .sqrOuter .sqrOuter (Outer p 0) (Outer p (p.k-8))
      (Carries (α := Origin p) (fun d => d.Pending 0) (fun d => d.Pending (p.k-8))) := by
    apply blocks (Outer p) (fun r (d : Origin p) => d.Pending r) _ (by omega)
    intro r hr hm
    have diag := diagonal (r := r) v (by omega)
    rw [ite_eq_right (by omega)] at diag
    have finish := row_end (r := r) v (by omega)
    have body : Effect .sqrMulHead .sqrBreak (Diagonal p r) (Mul p r (p.k-8) 8)
        (Carries (α := Origin p) (fun d => d.Cross r) (fun d => d.Complete r)) := by
      obtain ⟨t, run⟩ := mul_row (r := r) v (by omega) hm
      refine ⟨t, fun s hs => ?_⟩
      obtain ⟨w, hw, ctrl, prod⟩ := run s hs
      refine ⟨w, hw, ctrl, fun d hd => ?_⟩
      exact hd.row (by omega) (prod hd.2.1)
    apply chain diag
    apply chain body
    by_cases last : r+16 = p.k
    · rw [ite_eq_left last] at finish
      obtain ⟨tr, f⟩ := finish
      refine ⟨tr, fun u hu => ?_⟩
      obtain ⟨w, hw, ⟨h, sv, x, t, e, _⟩, kept⟩ := f u hu
      exact ⟨w, hw, ⟨h, sv, x, t.trans (by congr 1; omega), e⟩, fun d hd => (kept d hd).last last⟩
    · rw [ite_eq_right last] at finish
      exact chain finish (reload v (by omega))
  have diag := diagonal (r := p.k-8) v (by omega)
  rw [ite_eq_left (by omega)] at diag
  exact chain (init v) (chain rows diag)

end rind.aarch64.bn.sqr
