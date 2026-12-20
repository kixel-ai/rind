module
public import Rind.Aarch64.BnSqr8xTail
@[expose] public section

/-! The short subtraction, the pipelined subtraction and masked copy, and the common return. -/

open VG VG.AArch64 Rind.AArch64.BnMulMont rind.aarch64.asm rind.mont
namespace rind.aarch64.bn.sqr
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {p : Args} {u : S} {i j r c : Nat}

def Sub (p : Args) (i : Nat) (u : S) : Prop :=
  Base p u ∧ u.vg.gpr .x0 = ptr p.z (8*i) ∧ u.vg.gpr .x1 = ptr p.m (8*i+8) ∧
    u.vg.gpr .x2 = ptr (low p) (p.k+8*i+8) ∧ u.vg.gpr .x3 = ptr p.z 0 ∧
    u.vg.gpr .x27 = bytes (p.k-8-8*i)

def Copy (p : Args) (i : Nat) (u : S) : Prop :=
  Base p u ∧ u.vg.gpr .x1 = ptr (low p) (p.k+4*i) ∧ u.vg.gpr .x2 = ptr (low p) (4*i) ∧
    u.vg.gpr .x3 = ptr p.z (4*i) ∧ u.vg.gpr .x27 = bytes (p.k-4-4*i)

theorem sub_head (v : Width p) : Flow .sqrSubHead .sqrSub (Red p p.k 0) (Sub p 0) := by
  apply Flow.block (b := [])
  rintro u ⟨h, sv, x, t, _, _⟩
  have acc := h.access
  have z := sv.z.trans (ptr_zero p.z).symm
  have dec : bytes p.k - 64#64 = bytes (p.k-8) := dec_bytes v.small
  apply ex_of_eq
  · sqr_run [sqrSubHead, h.fp, v.af, z, t, h.width, dec]
  · rfl
  · refine ⟨rfl, ?_⟩
    sqr_out [x,t,z,dec]

theorem sub_step (v : Width p) (hi : i < p.k/8-1) :
    Flow .sqrSub (atLoop .sqrSub .sqrCopyHead (8*(i+1)) (p.k-8)) (Sub p i) (Sub p (i+1)) := by
  apply Flow.block (b := [.branch (decide (8*(i+1) < p.k-8))])
  rintro u ⟨h, z, m, t, a, n⟩
  have acc := h.access
  have := v.big
  have dec : bytes (p.k-8-8*i) - 64#64 = bytes (p.k-8-8*(i+1)) := by
    rw [show 64#64 = bytes 8 from rfl, dec_bytes (by omega), show p.k-8-8*i-8 = p.k-8-8*(i+1) by omega]
  apply ex_of_eq
  · sqr_run [sqrSub, z, m, t, n, dec]
  · rfl
  · refine ⟨nz_exit (n := .x27) (by omega) (by omega) ?_, ?_⟩
    · four_out [n,dec]
    · sqr_out [z,m,t,a,n,dec]

theorem copy_head (v : Width p) : Flow .sqrCopyHead .sqrCopy (Sub p (p.k/8-1)) (Copy p 0) := by
  apply Flow.block (b := [])
  rintro u ⟨h, z, _, _, a, _⟩
  have acc := h.access
  have := v.eight
  have := v.small
  have dec : bytes p.k - 32#64 = bytes (p.k-4) := dec_bytes (by omega : 4 ≤ p.k)
  apply ex_of_eq
  · sqr_run [sqrCopyHead, z, a, h.sp, h.fp, v.af, h.width, dec]
  · rfl
  · refine ⟨rfl, ?_⟩
    sqr_out [z,a,dec]

theorem copy_step (v : Width p) (hi : i < p.k/4-1) :
    Flow .sqrCopy (atLoop .sqrCopy .sqrCopyEnd (4*(i+1)) (p.k-4)) (Copy p i) (Copy p (i+1)) := by
  apply Flow.block (b := [.branch (decide (4*(i+1) < p.k-4))])
  rintro u ⟨h, x, t, z, n⟩
  have acc := h.access
  have := v.big
  have dec : bytes (p.k-4-4*i) - 32#64 = bytes (p.k-4-4*(i+1)) := by
    rw [show 32#64 = bytes 4 from rfl, dec_bytes (by omega), show p.k-4-4*i-4 = p.k-4-4*(i+1) by omega]
  apply ex_of_eq
  · sqr_run [sqrCopy, x, t, z, n, dec]
  · rfl
  · refine ⟨nz_exit (n := .x27) (by omega) (by omega) ?_, ?_⟩
    · four_out [n,dec]
    · sqr_out [x,t,z,n,dec]

theorem copy_end (v : Width p) : Flow .sqrCopyEnd .sqrDone (Copy p (p.k/4-1)) (Base p) := by
  apply Flow.block (b := [])
  rintro u ⟨h, _, t, z, _⟩
  have acc := h.access
  have := v.small
  apply ex_of_eq
  · sqr_run [sqrCopyEnd, t, z]
  · rfl
  · refine ⟨rfl, ?_⟩
    sqr_out [t,z]

theorem short (v : Width p) : Flow .sqrPost .sqrDone (Post p 0) (Base p) := by
  apply Flow.block (b := [])
  rintro u ⟨h, sv, _⟩
  have acc := h.access
  have := v.small
  have z := sv.z.trans (ptr_zero p.z).symm
  apply ex_of_eq
  · sqr_run [sqrPost, h.fp, v.af, h.sp, v.al, z]
  · rfl
  · refine ⟨rfl, ?_⟩
    sqr_out [z]

theorem finish (v : Width p) : Flow .sqrRed .sqrDone (Red p 0 0) (Base p) := by
  have := v.small
  have := v.eight
  by_cases hk : 8 = p.k
  · have post := test_post (r := 0) v v.small
    rw [ite_eq_left hk] at post
    exact (red v v.small).trans (post.trans (short v))
  have sub := Flow.loop (fun i => atLoop .sqrSub .sqrCopyHead (8*i) (p.k-8))
    (Sub p) 0 (p.k/8-1) (Nat.zero_le _) (by
      intro i _ hi
      rw [show atLoop .sqrSub .sqrCopyHead (8*i) (p.k-8) = .sqrSub from ite_eq_left (by omega)]
      exact sub_step v hi)
  have copy := Flow.loop (fun i => atLoop .sqrCopy .sqrCopyEnd (4*i) (p.k-4))
    (Copy p) 0 (p.k/4-1) (Nat.zero_le _) (by
      intro i _ hi
      rw [show atLoop .sqrCopy .sqrCopyEnd (4*i) (p.k-4) = .sqrCopy from ite_eq_left (by omega)]
      exact copy_step v hi)
  simp only [atLoop, ite_eq_left (by omega : 8*0 < p.k-8), ite_eq_right (by omega : ¬8*(p.k/8-1) < p.k-8)] at sub
  simp only [atLoop, ite_eq_left (by omega : 4*0 < p.k-4), ite_eq_right (by omega : ¬4*(p.k/4-1) < p.k-4)] at copy
  exact (reduction v (by omega)).trans ((sub_head v).trans (sub.trans
    ((copy_head v).trans (copy.trans (copy_end v)))))

theorem done (v : Width p) : ∃ t, ∀ u, Base p u → ∃ w, Run (some .sqrDone) u t w ∧
    w.vg.sp = p.sp ∧ w.vg.gpr .x0 = 1 := by
  suffices h : ∃ t, ∀ u, Base p u → ∃ w, execBlock I sqrDone u = some (w, t) ∧
      w.vg.sp = p.sp ∧ w.vg.gpr .x0 = 1 by
    obtain ⟨t, ht⟩ := h
    refine ⟨t ++ [] ++ [], fun u hu => ?_⟩
    obtain ⟨w, hw, result⟩ := ht u hu
    exact ⟨w, Run.step (l := .sqrDone) hw rfl Run.stop, result⟩
  refine ⟨?_, ?_⟩
  case refine_2 =>
    intro u h
    have acc := h.access
    apply ex_of_eq
    · sqr_run [sqrDone, h.fp, v.af, show (8 : Fin 16).val = 8 from rfl]
    · rfl
    · refine ⟨?_, ?_⟩
      all_goals four_out [h.fp]
      · rw [← ptr128]
        change fp p + 128#64 = p.sp
        rw [← fp_eq, BitVec.sub_add_cancel]
      · rfl

end rind.aarch64.bn.sqr
