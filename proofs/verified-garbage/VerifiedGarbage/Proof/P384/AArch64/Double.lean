module

public import VerifiedGarbage.Proof.P384.AArch64.Steps
public import VerifiedGarbage.Impl.P384.AArch64.Window
public import VerifiedGarbage.Proof.Fe58.AArch64.P521
public import VerifiedGarbage.Proof.Fe58.AArch64.Sym
import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.Snapshot
import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.Literal
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.P384.AArch64.Steps
meta import VerifiedGarbage.Impl.P384.AArch64.Window
meta import VerifiedGarbage.Proof.Fe58.AArch64.P521
meta import VerifiedGarbage.Proof.Fe58.AArch64.Sym
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.Snapshot
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.Literal
meta import VerifiedGarbage.Proof.Framework.Lit

/-!
# P-384's doubling on AArch64, as one block

The doubling (`dbl1`) is one block of code (`DblCode.double`), `dblS`'s field
operations inlined, scheduled together and their registers allocated again. A
certificate (`Sym.build`, untrusted) names each value both compute, and the
kernel checks (`dbl_check`) that the block ends with the words of slots 0, 1, 2
and 4 that the steps inlined (`stepsI dblS`) end with, `x19` and `x30` as they
were, and nothing from slot 10 on written; `dbl1_ok` takes what the steps do
(`stepsI_ev`) to the block (`Sym.T.transfer`).
-/

-- separate module: the kernel's check of the block, which a change to the multiplication's proofs does not rebuild

@[expose] public section

namespace VG.Proof.P384.AArch64

open VG VG.AArch64 VG.Impl.P384.AArch64
open VG.Proof.Mont.AArch64.P384Field (p)
open VG.Proof.Fe58.AArch64 (T M Kp Kv Area)

meta section
deriving instance Lean.ToExpr for VG.Proof.Fe58.AArch64.Sym.Op
deriving instance Lean.ToExpr for VG.Proof.Fe58.AArch64.Sym.Node
deriving instance Lean.ToExpr for VG.Proof.Weierstrass.AArch64.Forward.Tree
deriving instance Lean.ToExpr for VG.Proof.Fe58.AArch64.Sym.Built
end

materialize_value dblInline := stepsI dblS

forward_state dblCert := ((VG.Proof.Fe58.AArch64.Sym.build 60 (stepsI dblS) DblCode.double).getD ⟨.empty, [], []⟩ : VG.Proof.Fe58.AArch64.Sym.Built)

/-- The words that the doubling must leave as the steps do: slots 0, 1, 2 and 4. -/
abbrev dblObs : List Nat := List.range 18 ++ [24, 25, 26, 27, 28, 29]

kernel_fn VG.Proof.Fe58.AArch64.Sym.checkK

theorem dbl_check : VG.Proof.Fe58.AArch64.Sym.checkK dblCert.nodes 60 (stepsI dblS) DblCode.double dblCert.wa dblCert.wb dblObs [.x19, .x30] = true := by
  rw [show stepsI dblS = dblInline.lit from dblInline.lit_eq]
  lit_decide

/-- The slots whose elements the doubling gives: the accumulator's, `Y²` in slot 4, and those from slot 10 on. -/
def dblV (V : List Nat) : List Nat := (outV V dblS).filter fun n => decide (n ≤ 2 ∨ n = 4 ∨ 10 ≤ n)

theorem dbl_wr : ∀ i, wrSs dblS i → i < 60 := fun i ⟨s, hs, h1, h2⟩ => by
  have hall : ∀ s ∈ dblS, s.o + (if s.o = 8 then 2 else 1) ≤ 10 := by decide
  have := hall s hs
  split at this <;> rename_i c
  · rw [ite_eq_left c] at h2; omega
  · rw [ite_eq_right c] at h2; omega

theorem dbl_all : ∀ i < 60, wrSs dblS i := by
  have h : ∀ i < 60, ∃ s ∈ dblS, 6 * s.o ≤ i ∧ i < 6 * s.o + if s.o = 8 then 12 else 6 := by decide
  exact h

theorem dbl_regs {r : Reg} (hr : r ∉ stepR) : r = .x0 ∨ r = .x19 := by
  revert hr; cases r <;> decide

section
variable {b : Addr} {q : Nat} [NeZero q]

theorem sl_eq {m m' : M} {i : Nat} (h8 : i ≠ 8) (h : ∀ k, 6 * i ≤ k → k < 6 * i + 6 → m'.w k = m.w k) : sl m' i = sl m i := by
  rw [sl, sl, ite_eq_right h8]
  exact wv_congr h

theorem dbl1_ok (hq : q = p) {h : Fin q} (hh : 2 * h = 1) {V : List Nat} {m : M} (h0 : m.g .x0 = b) (hB : Bd V m)
    (hs : (V.all okN && okSs V dblS) = true) :
    T b dbl1 m fun m' => Bd (dblV V) m' ∧ (∀ n ∈ dblV V, ev q m' n = evs h (ev q m) dblS n) ∧ Kv stepR [.v31] (wrSs dblS) m m' := by
  refine T.call fun n gn vn wn => ?_
  have hn0 : n.g .x0 = b := (gn _ (by decide) (by decide) (by decide)).trans h0
  have sn : ∀ i, sl n i = sl m i := fun i => by rw [sl, sl, wn]
  have hBn : Bd V n := fun i hi h8 => (sn i).symm ▸ hB i hi h8
  obtain ⟨m1, m2, r1, r2, ho, hk, hx0, hhi, hv, _⟩ := VG.Proof.Fe58.AArch64.Sym.checkK_ok (b := (b : Area)) (show 60 ≤ 512 by decide) dbl_check (m := n) hn0
  refine VG.Proof.Fe58.AArch64.Sym.T.transfer (stepsI_ev hq hh dblS hn0 hBn hs) r1 r2 fun ⟨b1, e1, k1⟩ => ?_
  have s21 : ∀ i ∈ dblV V, i ≠ 8 → sl m2 i = sl m1 i := fun i hi h8 => by
    have hc := of_decide_eq_true (List.mem_filter.mp hi).2
    refine sl_eq h8 fun k h1 h2 => ?_
    rcases hc with hc | hc | hc
    · exact ho k (by simp only [List.mem_append, List.mem_range]; omega)
    · exact ho k (by subst hc; simp only [List.mem_append, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]; omega)
    · exact (hhi k (by omega)).trans (k1.w k fun hw => by have := dbl_wr k hw; omega).symm
  have mo : ∀ i ∈ dblV V, i ∈ outV V dblS := fun i hi => (List.mem_filter.mp hi).1
  refine ⟨hk .x30 (by simp), fun i hi h8 => (s21 i hi h8).symm ▸ b1 i (mo i hi) h8, fun i hi => ?_, ⟨fun r hr => ?_, fun r _ => by rw [hv, vn], fun i hi => ?_⟩⟩
  · have e : ev q n = ev q m := funext fun j => congrArg (Fin.ofNat q) (sn j)
    rw [← e, ← e1 i (mo i hi)]
    by_cases h8 : i = 8
    · subst h8; exact absurd (of_decide_eq_true (List.mem_filter.mp hi).2) (by decide)
    · exact congrArg (Fin.ofNat q) (s21 i hi h8)
  · rcases dbl_regs hr with rfl | rfl
    · exact hx0.trans (gn _ (by decide) (by decide) (by decide))
    · exact (hk .x19 (by simp)).trans (gn _ (by decide) (by decide) (by decide))
  · by_cases hi' : 60 ≤ i
    · rw [hhi i hi', wn]
    · exact absurd (dbl_all i (by omega)) hi

end

end VG.Proof.P384.AArch64
