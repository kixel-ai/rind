module
public import Rind.X86_64.RsazMulSetup
public import Rind.X86_64.RsazMulPass
@[expose] public section
open VG VG.X86_64 rind.x86_64.asm rind.x86_64.rsaz

set_option linter.unusedSimpArgs false

namespace rind.x86_64.rsaz_mul

/-! ## The routine -/

theorem qword_readW (M : Mem) (a : Addr) (i : Nat) (hi : i < 4) :
    qword256 (M.readW a 256) i = M.readW (a + BitVec.ofNat 64 (8 * i)) 64 := by
  have h := readW_extract M a 256 (8 * i) 8 (by norm_num) (by omega)
  rw [← h]; simp only [qword256]; congr 1; omega

theorem eval_e' {s : S} {z : Bool} (h : s.vg.zf = some z) : I.eval (Rind.X86_64.Cond.vg .e) s = some z := by
  simp only [Rind.X86_64.isa, Rind.X86_64.eval, VG.X86_64.eval, h, Option.map_some]

/-- `a` unless it crosses a page, when the routine swaps it with `b`. -/
def aOf (a b : Addr) : Addr := if pageOf a = 0 then a else b

/-- `b` unless `a` crosses a page. -/
def bOf (a b : Addr) : Addr := if pageOf a = 0 then b else a

/-- The stack pointer after the branch: the frame of the copy of `m` if it crosses a page. -/
def sp2Of (sp0 m : Addr) : Addr := if pageOf m = 0 then sp0 - 112#64 else frameC (sp0 - 112#64)

/-- Where the rounds read `m`: in place, or its copy if it crosses a page. -/
def nOf (sp0 m : Addr) : Addr := if pageOf m = 0 then m else frameC (sp0 - 112#64) + 64#64

/-- The branch's trace. -/
def brTrace (sp0 m : Addr) : List Leak :=
  if pageOf m = 0 then [.branch true] else .branch false :: copyTrace m (frameC (sp0 - 112#64))

/-- After the branch: the stack at `sp2Of`, `rcx` at `m` or its copy, which holds `m`'s words, and memory but the
copy as it was. -/
structure Mid (s₁ s₂ : S) (sp0 m : Addr) (n : Nat) (rest : List Region) : Prop where
  rsp : s₂.vg.gpr .rsp = sp2Of sp0 m
  rcx : s₂.vg.gpr .rcx = nOf sp0 m + 128#64
  wr : s₂.vg.wr = ⟨sp2Of sp0 m, n + (sp0.toNat - (sp2Of sp0 m).toNat)⟩ :: rest
  sp2 : sp0.toNat ≤ (sp2Of sp0 m).toNat + 943
  sp2' : (sp2Of sp0 m).toNat + 112 ≤ sp0.toNat
  mem : ∀ y, y.toNat < (sp2Of sp0 m).toNat ∨ sp0.toNat ≤ y.toNat + 48 → s₂.vg.mem y = s₁.vg.mem y
  nloc : nOf sp0 m = m ∨ (nOf sp0 m = sp2Of sp0 m + 64#64 ∧ (sp2Of sp0 m).toNat + 432 ≤ sp0.toNat)
  nw : ∀ c, c % 8 = 0 → c < 320 → word320 s₂.vg.mem (nOf sp0 m) c = word320 s₁.vg.mem m c
  xmm : ∀ x, s₂.vg.xmm x = 0
  ymmHi : ∀ x, s₂.vg.ymmHi x = 0
  gpr : ∀ g, g ≠ .rsp → g ≠ .rcx → s₂.vg.gpr g = s₁.vg.gpr g
  rd : s₂.vg.rd = s₁.vg.rd
  lo : s₂.lo = s₁.lo

set_option maxHeartbeats 1000000 in
theorem branch_ok (s s₁ : S) (sp0 : Addr) (n : Nat) (rest : List Region) (P : Pro s s₁ sp0 n rest)
    (hlo : s.lo.toNat + 1024 ≤ sp0.toNat) (rM : ⟨s.vg.gpr .rcx, 320⟩ ∈ s.vg.rd ++ rest)
    (hM : (s.vg.gpr .rcx).toNat + 320 ≤ 2 ^ 64)
    (hz : ∀ c, c % 8 = 0 → 288 ≤ c → c < 320 → word320 s₁.vg.mem (s.vg.gpr .rcx) c = 0) :
    ∃ s₂, Exec I (.ite (.vg .e) (.block []) (.block Rind.X86_64.RsazMul.copy)) s₁
      (brTrace sp0 (s.vg.gpr .rcx)) s₂ ∧ Mid s₁ s₂ sp0 (s.vg.gpr .rcx) n rest := by
  have hsp1 : (sp0 - 112#64).toNat = sp0.toNat - 112 := by bv_omega
  have hzf := P.zf
  have hrc := P.rcx
  generalize hmc : s.vg.gpr .rcx = m at *
  by_cases hc : pageOf m = 0
  · have e1 : sp2Of sp0 m = sp0 - 112#64 := by unfold sp2Of; rw [ite_eq_left hc]
    have e2 : nOf sp0 m = m := by unfold nOf; rw [ite_eq_left hc]
    have et : brTrace sp0 m = [.branch true] := by unfold brTrace; rw [ite_eq_left hc]
    refine ⟨s₁, ?_, ?_⟩
    · rw [et]; exact Exec.iteT (by rw [eval_e' hzf]; simp [hc]) (Exec.block rfl)
    · exact {
        rsp := by rw [P.rsp, e1]
        rcx := by rw [hrc, e2]
        wr := by rw [P.wr, e1, hsp1]; congr 2; omega
        sp2 := by rw [e1, hsp1]; omega
        sp2' := by rw [e1, hsp1]; omega
        mem := fun _ _ => rfl
        nloc := Or.inl e2
        nw := fun c _ _ => by rw [e2]
        xmm := P.xmm
        ymmHi := P.ymmHi
        gpr := fun _ _ _ => rfl
        rd := rfl
        lo := rfl }
  · have e1 : sp2Of sp0 m = frameC (sp0 - 112#64) := by unfold sp2Of; rw [ite_eq_right hc]
    have e2 : nOf sp0 m = frameC (sp0 - 112#64) + 64#64 := by unfold nOf; rw [ite_eq_right hc]
    have et : brTrace sp0 m = .branch false :: copyTrace m (frameC (sp0 - 112#64)) := by unfold brTrace; rw [ite_eq_right hc]
    have hfc := frameC_toNat (sp1 := sp0 - 112#64) (by omega)
    rw [hsp1] at hfc
    have f1 : (frameC (sp0 - 112#64)).toNat + 432 ≤ sp0.toNat := by omega
    have f2 : sp0.toNat ≤ (frameC (sp0 - 112#64)).toNat + 943 := by omega
    obtain ⟨s₂, hx, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := copy_ok s₁ (sp0 - 112#64) m (n + 112) rest P.rsp P.wr
      (by rw [P.lo, hsp1]; omega) (by omega) hrc P.xmm P.ymmHi (by rw [P.rd]; exact rM) hM
    generalize frameC (sp0 - 112#64) = fC at *
    refine ⟨s₂, ?_, ?_⟩
    · rw [et]; exact Exec.iteF (by rw [eval_e' hzf]; rw [beq_false_of_ne hc]) (Exec.block hx)
    · exact {
        rsp := by rw [h1, e1]
        rcx := by rw [h2, e2, BitVec.add_assoc]; rfl
        wr := by rw [h3, e1, hsp1]; congr 2; omega
        sp2 := by rw [e1]; omega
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
        xmm := h5
        ymmHi := h6
        gpr := h9
        rd := by rw [h7]
        lo := h8 }

end rind.x86_64.rsaz_mul
