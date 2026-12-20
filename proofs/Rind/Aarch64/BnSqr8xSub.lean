module
public import Rind.Aarch64.BnSqr8xSelect
@[expose] public section

/-! The pipelined eight-limb subtraction. -/

open VG VG.AArch64 Rind.AArch64.BnMulMont rind.aarch64.asm rind.mont
namespace rind.aarch64.bn.sqr
set_option linter.unusedSimpArgs false
set_option exponentiation.threshold 512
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

theorem Layout.readScratch (l : Layout p) {m : Mem} {x : W} (hi : i < 2*p.k+16) (hj : j < p.k) :
    (m.write (ptr p.z j) 8 x).read (ptr (low p) i) 8 = m.read (ptr (low p) i) 8 :=
  other_array (fun a ha hb => l.sep a hb ha) hi hj x

theorem Layout.readMod (l : Layout p) {m : Mem} {x : W} (hi : i < p.k) (hj : j < p.k) :
    (m.write (ptr p.z j) 8 x).read (ptr p.m i) 8 = m.read (ptr p.m i) 8 :=
  other_array l.zm hi hj x

theorem Layout.readZ (l : Layout p) {m : Mem} {x : W} (hi : i < p.k) (hj : j < 2*p.k+16) :
    (m.write (ptr (low p) j) 8 x).read (ptr p.z i) 8 = m.read (ptr p.z i) 8 :=
  other_array l.sep hi hj x

theorem dst_read {m : Mem} {x : W} (v : Width p) (hi : i < p.k) (hj : j < p.k) (ne : i ≠ j) :
    (m.write (ptr p.z j) 8 x).read (ptr p.z i) 8 = m.read (ptr p.z i) 8 := by
  have := v.big
  exact other_slot _ _ _ (by omega) (by omega) ne

theorem sub_head (v : Width p) :
    Effect .sqrSubHead .sqrSub (Red p p.k 0) (Sub p 0)
      (Carries (α := Target p) Target.Long (fun d => d.SubData 0)) := by
  apply Effect.block (b := [])
  rintro u ⟨h, sv, x, t, _, _⟩
  have acc := h.access
  have z := sv.z.trans (ptr_zero p.z).symm
  have dec : bytes p.k - 64#64 = bytes (p.k-8) := dec_bytes v.small
  apply ex_of_eq
  · sqr_run [sqrSubHead, h.fp, v.af, z, t, h.width, dec]
  · rfl
  · refine ⟨rfl, ?_, fun d hd => ?_⟩
    · sqr_out [x,t,z,dec]
    obtain ⟨safe, upper, top, a, n⟩ := hd
    obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7⟩ := oct_words a
    obtain ⟨n0,n1,n2,n3,n4,n5,n6,n7⟩ := oct_words n
    have first : adcV (d.t 0) (~~~d.n 0) true = d.delta 0 ∧
        carry (d.t 0) (~~~d.n 0) true = !(borrow d.t d.n 1) := sbc d.t d.n 0
    refine ⟨safe, upper, top, fun _ h => by omega, ?_⟩
    four_out [a0,a1,a2,a3,a4,a5,a6,a7,n0,n1,n2,n3,n4,n5,n6,n7,first,sbc,Target.delta,and_self]

theorem sub_step (v : Width p) (hi : i < p.k/8-1) :
    Effect .sqrSub (atLoop .sqrSub .sqrCopyHead (8*(i+1)) (p.k-8)) (Sub p i) (Sub p (i+1))
      (Carries (α := Target p) (fun d => d.SubData (8*i)) (fun d => d.SubData (8*(i+1)))) := by
  apply Effect.block (b := [.branch (decide (8*(i+1) < p.k-8))])
  rintro u ⟨h, z, m, t, a, n⟩
  have acc := h.access
  have := v.big
  have dec : bytes (p.k-8-8*i) - 64#64 = bytes (p.k-8-8*(i+1)) := by
    rw [show 64#64 = bytes 8 from rfl, dec_bytes (by omega), show p.k-8-8*i-8 = p.k-8-8*(i+1) by omega]
  apply ex_of_eq
  · sqr_run [sqrSub, z, m, t, n, dec]
  · rfl
  · refine ⟨nz_exit (n := .x27) (by omega) (by omega) ?_, ?_, ?_⟩
    · four_out [n,dec]
    · sqr_out [z,m,t,a,n,dec]
    · intro d hd
      obtain ⟨⟨vec,oth,keep⟩,upper,top,out,regs⟩ := hd
      have loadN (j : Nat) (hj : j < p.k) := keep.readN d.layout hj
      have loadT (j : Nat) (hj : j < p.k) := upper j (Nat.zero_le j) hj
      refine ⟨⟨vec,oth,?_⟩, ?_, top, ?_, ?_⟩
      all_goals four_out [z,m,t,regs,ptr40,ptr56,Target.delta,sbc]
      · iterate 8 refine Protected.write ?_ d.layout (by omega) _
        exact keep
      · intro j _ hj
        simp (disch := omega) only [d.layout.readScratch]
        exact loadT j hj
      · rw [show 8*(i+1) = 8*i+8 by omega]
        repeat' refine Prefix.push ?_ (by omega)
        exact out
      · simp (disch := omega) only [d.layout.readScratch, d.layout.readMod, loadN,
          show 8*(i+1) = 8*i+8 by omega, Nat.add_assoc, Nat.reduceAdd, loadT, sbc, Target.n, and_self]

end rind.aarch64.bn.sqr
