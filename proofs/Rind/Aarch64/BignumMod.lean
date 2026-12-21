module
public import Rind.Aarch64.BignumLoops
public import RindIsa.AArch64.BignumModAdd
public import RindIsa.AArch64.BignumModSub
@[expose] public section

open VG VG.AArch64 Rind.AArch64 rind.aarch64.asm rind.aarch64.bignum

namespace rind.aarch64

/-! Modular addition and subtraction use the same byte cursor and countdown
in each pass. The carry and the mask between passes can have any value. -/

namespace bignum

private def Cursor (k j : Nat) (s : S) : Prop :=
  Four k s ∧ s.vg.gpr .x5 = BitVec.ofNat 64 (8*j) ∧ num s .x6 = k-j

private theorem pass {body : Prog I} {s : S} {k : Nat} (hk : 0 < k) (h : Cursor k 0 s)
    (step : ∀ j t, j < k → Cursor k j t → WP I body t (Cursor k (j+1))) :
    WP I (.loop body (.vg (.nonzero .x .x6))) s (Four k) := by
  refine walkTo (Cursor k) hk h ?_ (fun _ inv => inv.1)
  intro j t hj ht
  exact (step j t hj ht).mono fun u hu => ⟨hu, latch (u.vg.gpr .x6) hu.2.2⟩

private theorem beginPass {s : S} {k : Nat} (h : Four k s) :
    WP I (.block [.addsZr .x6 .x0]) s fun t =>
      Four k t ∧ num t .x6 = k ∧ I.eval (.flags .eq) t = some (decide (k = 0)) := by
  limb_block
  have id : adcV (s.vg.gpr .x0) 0 false = s.vg.gpr .x0 := by simp [adcV]
  refine ⟨h, ?_, ?_⟩
  · change (adcV (s.vg.gpr .x0) 0 false).toNat = k
    rw [id]; exact h.1
  · change some (decide (adcV (s.vg.gpr .x0) 0 false = 0)) = _
    rw [id, ← h.1]
    apply congrArg some
    apply Bool.eq_iff_iff.mpr
    simp [num]; bv_omega

open BignumModAdd in
private theorem sum {s : S} {k : Nat} (hk : 0 < k) (h : Cursor k 0 s) :
    WP I addLoop s (Four k) := by
  apply pass hk h
  rintro j t hj ⟨p, off, cnt⟩
  have a := p.2.2.1.offset off hj
  have b := p.2.2.2.1.offset off hj
  have z := p.2.1.offset off hj
  limb_block
  exact ⟨p, bump off, dec cnt hj⟩

open BignumModSub in
private theorem diff {s : S} {k : Nat} (hk : 0 < k) (h : Cursor k 0 s) :
    WP I subLoop s (Four k) := by
  apply pass hk h
  rintro j t hj ⟨p, off, cnt⟩
  have a := p.2.2.1.offset off hj
  have b := p.2.2.2.1.offset off hj
  have z := p.2.1.offset off hj
  limb_block
  exact ⟨p, bump off, dec cnt hj⟩

open BignumModAdd in
private theorem comparePass {s : S} {k : Nat} (hk : 0 < k) (h : Cursor k 0 s) :
    WP I cmpLoop s (Four k) := by
  apply pass hk h
  rintro j t hj ⟨p, off, cnt⟩
  have a := p.2.1.read.offset off hj
  have b := p.2.2.2.2.offset off hj
  limb_block
  exact ⟨p, bump off, dec cnt hj⟩

private theorem mask {s : S} {is : List Ins} {Q : S → Prop}
    (h : ∀ b : Addr, WP I (.block is)
      {s with vg := s.vg.addWithCarry .x .x9 (s.vg.gpr .x9) b s.vg.c} Q) :
    WP I (.block (.sbcsZr .x9 .x9 :: is)) s Q := by
  apply WP.block_append (M := I) (l₁ := [.sbcsZr .x9 .x9]) (l₂ := is)
  exact ⟨_, _, .block rfl, h (~~~0#64)⟩

end bignum

namespace bignumModAdd
open BignumModAdd

def Pre (s : S) := Four (num s .x0) s

theorem wp (s : S) (h : Pre s) : WP I prog s (fun _ => True) := by
  let k := num s .x0
  apply WP.seq
  apply (beginPass h).mono
  rintro t ⟨p, cnt, test⟩
  refine WP.ite _ test (fun _ => .block_nil trivial) ?_
  intro ne
  have hk : 0 < k := by simp at ne; omega
  apply WP.seq
  limb_block
  apply WP.seq
  refine WP.mono (sum hk ?_) ?_
  · exact ⟨p, rfl, cnt⟩
  intro u q
  apply WP.seq
  limb_block
  apply WP.seq
  refine WP.mono (comparePass hk ?_) ?_
  · exact ⟨q, rfl, q.1⟩
  intro v d
  apply WP.seq
  apply mask
  intro ones
  limb_block
  refine WP.mono (pass hk ?_ ?_) (fun _ _ => trivial)
  · exact ⟨d, rfl, d.1⟩
  rintro j w hj ⟨f, off, n⟩
  have a := f.2.1.read.offset off hj
  have b := f.2.2.2.2.offset off hj
  have z := f.2.1.offset off hj
  limb_block
  exact ⟨f, bump off, dec n hj⟩

end bignumModAdd

namespace bignumModSub
open BignumModSub

def Pre (s : S) := Four (num s .x0) s

theorem wp (s : S) (h : Pre s) : WP I prog s (fun _ => True) := by
  let k := num s .x0
  apply WP.seq
  apply (beginPass h).mono
  rintro t ⟨p, cnt, test⟩
  refine WP.ite _ test (fun _ => .block_nil trivial) ?_
  intro ne
  have hk : 0 < k := by simp at ne; omega
  apply WP.seq
  limb_block
  apply WP.seq
  refine WP.mono (diff hk ?_) ?_
  · exact ⟨p, rfl, cnt⟩
  intro u q
  apply WP.seq
  limb_block
  refine WP.mono (pass hk ?_ ?_) (fun _ _ => trivial)
  · exact ⟨q, rfl, q.1⟩
  rintro j w hj ⟨f, off, n⟩
  have a := f.2.1.read.offset off hj
  have b := f.2.2.2.2.offset off hj
  have z := f.2.1.offset off hj
  limb_block
  exact ⟨f, bump off, dec n hj⟩

end bignumModSub
end rind.aarch64
