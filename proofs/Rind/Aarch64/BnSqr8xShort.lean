module
public import Rind.Aarch64.BnSqr8xCopy
@[expose] public section

/-! The eight-limb exit saves C before subtracting and selects entirely in registers. -/

open VG VG.AArch64 Rind.AArch64.BnMulMont rind.aarch64.asm rind.mont
namespace rind.aarch64.bn.sqr
set_option linter.unusedSimpArgs false
set_option exponentiation.threshold 512
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {p : Args} {u : S} {i j r c : Nat}

theorem short (v : Width p) (hk : 8 = p.k) :
    Effect .sqrPost .sqrDone (Post p 0) (Base p)
      (Carries (α := Target p) Target.Short Target.Ready) := by
  apply Effect.block (b := [])
  rintro u ⟨h, sv, _⟩
  have acc := h.access
  have := v.small
  have z := sv.z.trans (ptr_zero p.z).symm
  apply ex_of_eq
  · sqr_run [sqrPost, h.fp, v.af, h.sp, v.al, z]
  · rfl
  · refine ⟨rfl, ?_, fun d hd => ?_⟩
    · sqr_out [z]
    obtain ⟨⟨vec,oth,keep⟩,top,a,n⟩ := hd
    obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7⟩ := oct_words a
    obtain ⟨n0,n1,n2,n3,n4,n5,n6,n7⟩ := oct_words n
    have first : adcV (d.t 0) (~~~d.n 0) true = d.delta 0 ∧
        carry (d.t 0) (~~~d.n 0) true = !(borrow d.t d.n 1) := sbc d.t d.n 0
    have out : Prefix u.vg.mem p.z d.result 0 := fun _ h => by omega
    refine ⟨⟨vec,oth,?_⟩, ?_, ?_⟩
    all_goals four_out [h.fp,h.sp,z,ptr40,ptr56,ptr72,ptr104,ptr112,CondCode.holds,
      a0,a1,a2,a3,a4,a5,a6,a7,n0,n1,n2,n3,n4,n5,n6,n7,first,sbc,top]
    · iterate 8 refine Protected.write ?_ d.layout (by omega) _
      iterate 16 refine Protected.store v (by omega) ?_
      exact keep
    · exact keep.saved 1 (by decide)
    · have final : carry (d.t 8) (~~~0#64) (!(borrow d.t d.n 8)) = noBorrow d.t d.n p.k := by
        rw [← hk]; rfl
      simp only [final, Target.delta]
      apply prefix_end hk
      iterate 8 refine d.push ?_ (by omega)
      iterate 16 refine clear_prefix d.layout (by omega) (by omega) ?_
      exact out

end rind.aarch64.bn.sqr
