module

public import VerifiedGarbage.Proof.Framework.X86_64.ScrubChecks
public import VerifiedGarbage.Proof.Framework.CallErase
public import VerifiedGarbage.Proof.Framework.X86_64.Call
import VerifiedGarbage.Proof.Framework.Omega

/-! The stack depth of x86-64 code with its holes filled (`Code.fillDeep`),
and how deeply its calls nest, are at most those of the code with the holes
plus those of the callee filled in. -/

@[expose] public section

namespace VG

theorem Code.x86_64Depth_eraseNames (c : Prog X86_64.isa) : c.eraseNames.x86_64Depth = c.x86_64Depth := by
  induction c <;> simp_all [Code.eraseNames, Code.x86_64Depth]

theorem Code.x86_64Depth_fillDeep_le (b : Prog X86_64.isa) :
    ∀ e : Prog X86_64.isa, (Code.fillDeep b e).x86_64Depth ≤ e.x86_64Depth + b.x86_64Depth
  | .block _ => Nat.zero_le _
  | .seq x y => by
    have := x86_64Depth_fillDeep_le b x; have := x86_64Depth_fillDeep_le b y
    simp only [Code.fillDeep, Code.x86_64Depth]; omega
  | .ite _ t e => by
    have := x86_64Depth_fillDeep_le b t; have := x86_64Depth_fillDeep_le b e
    simp only [Code.fillDeep, Code.x86_64Depth]; omega
  | .loop x _ => by simpa only [Code.fillDeep, Code.x86_64Depth] using x86_64Depth_fillDeep_le b x
  | .call _ (.block []) => by simp only [Code.fillDeep, Code.x86_64Depth]; omega
  | .call _ (.block (_ :: _)) => Nat.le_add_right _ _
  | .call _ (.seq x y) => by
    have := x86_64Depth_fillDeep_le b (.seq x y)
    simp only [Code.fillDeep, Code.x86_64Depth] at this ⊢; omega
  | .call _ (.ite cd t e) => by
    have := x86_64Depth_fillDeep_le b (.ite cd t e)
    simp only [Code.fillDeep, Code.x86_64Depth] at this ⊢; omega
  | .call _ (.loop x cd) => by
    have := x86_64Depth_fillDeep_le b (.loop x cd)
    simp only [Code.fillDeep, Code.x86_64Depth] at this ⊢; omega
  | .call _ (.call n x) => by
    have := x86_64Depth_fillDeep_le b (.call n x)
    simp only [Code.fillDeep, Code.x86_64Depth] at this ⊢; omega
  | .call _ (.frame i x j) => by
    have := x86_64Depth_fillDeep_le b (.frame i x j)
    simp only [Code.fillDeep, Code.x86_64Depth] at this ⊢; omega
  | .call _ (.icall i n x y) => by
    have := x86_64Depth_fillDeep_le b (.icall i n x y)
    simp only [Code.fillDeep, Code.x86_64Depth] at this ⊢; omega
  | .frame _ x _ => by
    have := x86_64Depth_fillDeep_le b x
    simp only [Code.fillDeep, Code.x86_64Depth]; omega
  | .icall _ _ x y => by
    have := x86_64Depth_fillDeep_le b x; have := x86_64Depth_fillDeep_le b y
    simp only [Code.fillDeep, Code.x86_64Depth]; omega

/-- So code whose callee's is 0 has that of the code with holes. -/
theorem Code.x86_64Depth_le_of_fillDeep {a b e : Prog X86_64.isa} {d : Nat}
    (h : a.eraseNames = Code.fillDeep b.eraseNames e) (hb : b.x86_64Depth = 0) (he : e.x86_64Depth ≤ d) :
    a.x86_64Depth ≤ d := by
  rw [← Code.x86_64Depth_eraseNames, h]
  have := Code.x86_64Depth_fillDeep_le b.eraseNames e
  rw [Code.x86_64Depth_eraseNames] at this
  omega

theorem Code.depth_eraseNames (c : Prog X86_64.isa) : c.eraseNames.depth = c.depth := by
  induction c <;> simp_all [Code.eraseNames, Code.depth]

theorem Code.depth_fillDeep_le (b : Prog X86_64.isa) :
    ∀ e : Prog X86_64.isa, (Code.fillDeep b e).depth ≤ e.depth + b.depth
  | .block _ => Nat.zero_le _
  | .seq x y => by
    have := depth_fillDeep_le b x; have := depth_fillDeep_le b y
    simp only [Code.fillDeep, Code.depth]; omega
  | .ite _ t e => by
    have := depth_fillDeep_le b t; have := depth_fillDeep_le b e
    simp only [Code.fillDeep, Code.depth]; omega
  | .loop x _ => by simpa only [Code.fillDeep, Code.depth] using depth_fillDeep_le b x
  | .call _ (.block []) => by simp only [Code.fillDeep, Code.depth]; omega
  | .call _ (.block (_ :: _)) => Nat.le_add_right _ _
  | .call _ (.seq x y) => by
    have := depth_fillDeep_le b (.seq x y)
    simp only [Code.fillDeep, Code.depth] at this ⊢; omega
  | .call _ (.ite cd t e) => by
    have := depth_fillDeep_le b (.ite cd t e)
    simp only [Code.fillDeep, Code.depth] at this ⊢; omega
  | .call _ (.loop x cd) => by
    have := depth_fillDeep_le b (.loop x cd)
    simp only [Code.fillDeep, Code.depth] at this ⊢; omega
  | .call _ (.call n x) => by
    have := depth_fillDeep_le b (.call n x)
    simp only [Code.fillDeep, Code.depth] at this ⊢; omega
  | .call _ (.frame i x j) => by
    have := depth_fillDeep_le b (.frame i x j)
    simp only [Code.fillDeep, Code.depth] at this ⊢; omega
  | .call _ (.icall i n x y) => by
    have := depth_fillDeep_le b (.icall i n x y)
    simp only [Code.fillDeep, Code.depth] at this ⊢; omega
  | .frame _ x _ => by
    have := depth_fillDeep_le b x
    simp only [Code.fillDeep, Code.depth]; omega
  | .icall _ _ x y => by
    have := depth_fillDeep_le b x; have := depth_fillDeep_le b y
    simp only [Code.fillDeep, Code.depth]; omega

/-- So code whose callee's is 0 has that of the code with holes. -/
theorem Code.depth_le_of_fillDeep {a b e : Prog X86_64.isa} {d : Nat}
    (h : a.eraseNames = Code.fillDeep b.eraseNames e) (hb : b.depth = 0) (he : e.depth ≤ d) :
    a.depth ≤ d := by
  rw [← Code.depth_eraseNames, h]
  have := Code.depth_fillDeep_le b.eraseNames e
  rw [Code.depth_eraseNames] at this
  omega

end VG
