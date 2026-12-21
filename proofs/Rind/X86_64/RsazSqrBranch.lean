module
public import Rind.X86_64.RsazSqrSetup
public import Rind.X86_64.RsazMulBranch
@[expose] public section
set_option maxRecDepth 8192

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.rsaz
open rind.x86_64.rsaz_mul

set_option linter.unusedSimpArgs false

namespace rind.x86_64.rsaz_sqr

/-- The stack pointer after the branch: the frame of the copy of `m` if it crosses a page. -/
def afterCopy (sp0 m : Addr) : Addr := if pageOf m = 0 then sp0 - 880#64 else copyFrame (sp0 - 880#64)

/-- Where the rounds read `m`: in place, or its copy if it crosses a page. -/
def modPtr (sp0 m : Addr) : Addr := if pageOf m = 0 then m else copyFrame (sp0 - 880#64) + 832#64

/-- The branch's trace. -/
def branchLeaks (sp0 m : Addr) : List Leak :=
  if pageOf m = 0 then [.branch true] else .branch false :: copyLeaks m (copyFrame (sp0 - 880#64))

/-- After the branch: the stack at `afterCopy`, `r13` at `m` or its copy, which holds `m`'s words, and memory but the
copy as it was. -/
structure Copied (s₁ s₂ : S) (sp0 m : Addr) (n : Nat) (rest : List Region) : Prop where
  rsp : s₂.vg.gpr .rsp = afterCopy sp0 m
  r13 : s₂.vg.gpr .r13 = modPtr sp0 m + 128#64
  wr : s₂.vg.wr = ⟨afterCopy sp0 m, n + (sp0.toNat - (afterCopy sp0 m).toNat)⟩ :: rest
  sp2 : sp0.toNat ≤ (afterCopy sp0 m).toNat + 3247
  aligned : s₂.lo.toNat ≤ (sqrFrame (afterCopy sp0 m)).toNat
  sp2' : (afterCopy sp0 m).toNat + 880 ≤ sp0.toNat
  mem : ∀ y, y.toNat < (afterCopy sp0 m).toNat ∨ sp0.toNat ≤ y.toNat + 48 → s₂.vg.mem y = s₁.vg.mem y
  nloc : modPtr sp0 m = m ∨ (modPtr sp0 m = afterCopy sp0 m + 832#64 ∧ (afterCopy sp0 m).toNat + 1200 ≤ sp0.toNat)
  nw : ∀ c, c % 8 = 0 → c < 320 → word320 s₂.vg.mem (modPtr sp0 m) c = word320 s₁.vg.mem m c
  gpr : ∀ g, g ≠ .rsp → g ≠ .r13 → s₂.vg.gpr g = s₁.vg.gpr g
  rd : s₂.vg.rd = s₁.vg.rd
  lo : s₂.lo = s₁.lo

set_option maxHeartbeats 1000000 in
theorem sqr_branch_ok (s s₁ : S) (sp0 : Addr) (n : Nat) (rest : List Region) (P : Saved s s₁ sp0 n rest)
    (hlo : s.lo.toNat + 3248 ≤ sp0.toNat) (rM : ⟨s.vg.gpr .rdx, 320⟩ ∈ s.vg.rd ++ rest)
    (hM : (s.vg.gpr .rdx).toNat + 320 ≤ 2 ^ 64)
    (hz : ∀ c, c % 8 = 0 → 288 ≤ c → c < 320 → word320 s₁.vg.mem (s.vg.gpr .rdx) c = 0) :
    ∃ s₂, Exec I (.ite (.vg .e) (.block []) (.block Rind.X86_64.RsazSqr.copy)) s₁
      (branchLeaks sp0 (s.vg.gpr .rdx)) s₂ ∧ Copied s₁ s₂ sp0 (s.vg.gpr .rdx) n rest := by
  have hsp1 : (sp0 - 880#64).toNat = sp0.toNat - 880 := by bv_omega
  have hzf := P.zf
  have hrc := P.r13
  generalize hmc : s.vg.gpr .rdx = m at *
  by_cases hc : pageOf m = 0
  · have e1 : afterCopy sp0 m = sp0 - 880#64 := by unfold afterCopy; rw [ite_eq_left hc]
    have e2 : modPtr sp0 m = m := by unfold modPtr; rw [ite_eq_left hc]
    have et : branchLeaks sp0 m = [.branch true] := by unfold branchLeaks; rw [ite_eq_left hc]
    refine ⟨s₁, ?_, ?_⟩
    · rw [et]; exact Exec.iteT (by rw [eval_e' hzf]; simp [hc]) (Exec.block rfl)
    · exact {
        rsp := by rw [P.rsp, e1]
        r13 := by rw [hrc, e2]
        wr := by rw [P.wr, e1, hsp1]; congr 2; omega
        sp2 := by rw [e1, hsp1]; omega
        aligned := by rw [P.lo, e1, sqrFrame_toNat, hsp1]; omega
        sp2' := by rw [e1, hsp1]; omega
        mem := fun _ _ => rfl
        nloc := Or.inl e2
        nw := fun c _ _ => by rw [e2]
        gpr := fun _ _ _ => rfl
        rd := rfl
        lo := rfl }
  · have e1 : afterCopy sp0 m = copyFrame (sp0 - 880#64) := by unfold afterCopy; rw [ite_eq_right hc]
    have e2 : modPtr sp0 m = copyFrame (sp0 - 880#64) + 832#64 := by unfold modPtr; rw [ite_eq_right hc]
    have et : branchLeaks sp0 m = .branch false :: copyLeaks m (copyFrame (sp0 - 880#64)) := by unfold branchLeaks; rw [ite_eq_right hc]
    have hfc := copyFrame_toNat (sp1 := sp0 - 880#64) (by omega)
    rw [hsp1] at hfc
    have f1 : (copyFrame (sp0 - 880#64)).toNat + 1200 ≤ sp0.toNat := by omega
    have f2 : sp0.toNat ≤ (copyFrame (sp0 - 880#64)).toNat + 3247 := by omega
    obtain ⟨s₂, hx, h1, h2, h3, h4, h7, h8, h9⟩ := sqr_copy_ok s₁ (sp0 - 880#64) m (n + 880) rest P.rsp P.wr
      (by rw [P.lo, hsp1]; omega) (by omega) hrc P.xmm P.ymmHi (by rw [P.rd]; exact rM) hM
    have halign := sqrFrame_toNat (copyFrame (sp0 - 880#64))
    generalize copyFrame (sp0 - 880#64) = fC at *
    refine ⟨s₂, ?_, ?_⟩
    · rw [et]; exact Exec.iteF (by rw [eval_e' hzf]; rw [beq_false_of_ne hc]) (Exec.block hx)
    · exact {
        rsp := by rw [h1, e1]
        r13 := by rw [h2, e2, BitVec.add_assoc]; rfl
        wr := by rw [h3, e1, hsp1]; congr 2; omega
        sp2 := by rw [e1]; omega
        aligned := by rw [h8, P.lo, e1, halign]; omega
        sp2' := by rw [e1]; omega
        mem := fun y hy => by
          rw [e1] at hy
          rw [h4, writesRev_other _ _ _ _ (by norm_num) (by simp only [List.length_cons, List.length_nil]; bv_omega)]
        nloc := Or.inr ⟨by rw [e2, e1], by rw [e1]; exact f1⟩
        nw := fun c c8 c320 => by
          rw [e2, h4]
          obtain ⟨j, rfl⟩ : ∃ j, c = 8 * j := ⟨c / 8, by omega⟩
          by_cases hj : j < 36
          · rw [word320, ite_eq_left c320, word320, ite_eq_left c320,
              writesRev_read _ _ _ (by norm_num) j (by simp only [List.length_cons, List.length_nil]; omega)]
            have hg : [0#256, mrow s₁ m 8, mrow s₁ m 7, mrow s₁ m 6, mrow s₁ m 5, mrow s₁ m 4, mrow s₁ m 3,
                mrow s₁ m 2, mrow s₁ m 1, mrow s₁ m 0].reverse.getD (j / 4) 0 = mrow s₁ m (j / 4) := by
              have : j / 4 < 9 := by omega
              generalize j / 4 = q at *
              interval_cases q <;> rfl
            rw [hg, mrow, qword_readW _ _ _ (by omega), off_off]
            congr 3; omega
          · rw [hz (8 * j) c8 (by omega) c320, word320, ite_eq_left c320,
              writesRev_read _ _ _ (by norm_num) j (by simp only [List.length_cons, List.length_nil]; omega)]
            have hg : [0#256, mrow s₁ m 8, mrow s₁ m 7, mrow s₁ m 6, mrow s₁ m 5, mrow s₁ m 4, mrow s₁ m 3,
                mrow s₁ m 2, mrow s₁ m 1, mrow s₁ m 0].reverse.getD (j / 4) 0 = 0#256 := by
              have : j / 4 = 9 := by omega
              rw [this]; rfl
            rw [hg]; simp [qword256]
        gpr := h9
        rd := by rw [h7]
        lo := h8 }

end rind.x86_64.rsaz_sqr
