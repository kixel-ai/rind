module
public import Trial.Vector
@[expose] public section

/-! Narrowing and polynomial multiplication. -/

namespace Trial
open Armv9
set_option maxHeartbeats 200000
set_option autoImplicit true

variable [Hooks] [El0]

theorem lowHalf (hd : d ≤ 31) {v v' : BitVec 64} (e : v = v') : Refines Eq (Functions.Vpart_set (d : Nat) ((0 : Nat) : Int) 64 v) (ArmPilot.V_set d 64 v') := by
  subst e; unfold Functions.Vpart_set
  refine Refines.assert (by simp; omega) (Refines.assert rfl ?_)
  exact Refines.assert rfl (Refines.assert rfl (V_set hd (by simp)))

theorem highHalf (hd : d ≤ 31) {v v' : BitVec 64} (e : v = v') : Refines Eq (Functions.Vpart_set (d : Nat) ((1 : Nat) : Int) 64 v)
    (ArmPilot.V_read d 64 >>= fun low => ArmPilot.V_set d 128 (v' ++ low)) := by
  subst e; unfold Functions.Vpart_set
  refine Refines.assert (by simp; omega) (Refines.assert rfl (Refines.assert rfl ?_))
  refine Refines.bind (V_read hd (by simp)) ?_; intro _ _ e; subst e
  exact V_set' hd (by simp) (by simp [Sail.BitVec.extractLsb, BitVec.extractLsb])

omit [Hooks] [El0] in
theorem difference (a b : BitVec 32) : BitVec.ofInt 16 (((a.toNat : Int) - b.toNat) / 2 ^ 16) = (a - b).extractLsb' 16 16 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_sub, Nat.shiftRight_eq_div_pow]
  omega

theorem lowLanes {f : Int → β → Armv9.SailM (ForInStep β)} {K : Int} {g : Nat → BitVec 16} {result : β → BitVec 64} {s : β} (hd : d ≤ 31) (hK : K = (4 : Nat))
    (body : ∀ i : Nat, i < 4 → ∀ s, Puts (f i s) result (result s) (i * 16) 16 (g i)) :
    Refines Eq (forIn ({ start := 0, stop := K - 1, step := 1, step_pos := ne } : Sail.IntRange) s f >>= fun s => Functions.Vpart_set (d : Nat) ((0 : Nat) : Int) 64 (result s))
      (ArmPilot.V_set d 64 (ArmPilot.lanes g 3)) := by
  rw [loop _ 4 (by omega)]
  exact Refines.lanes (k := 4) g result rfl (by decide) body fun s h => lowHalf hd (h.trans (BitVec.setWidth_eq _))

theorem highLanes {f : Int → β → Armv9.SailM (ForInStep β)} {K : Int} {g : Nat → BitVec 16} {result : β → BitVec 64} {s : β} (hd : d ≤ 31) (hK : K = (4 : Nat))
    (body : ∀ i : Nat, i < 4 → ∀ s, Puts (f i s) result (result s) (i * 16) 16 (g i)) :
    Refines Eq (forIn ({ start := 0, stop := K - 1, step := 1, step_pos := ne } : Sail.IntRange) s f >>= fun s => Functions.Vpart_set (d : Nat) ((1 : Nat) : Int) 64 (result s))
      (ArmPilot.V_read d 64 >>= fun low => ArmPilot.V_set d 128 (ArmPilot.lanes g 3 ++ low)) := by
  rw [loop _ 4 (by omega)]
  exact Refines.lanes (k := 4) g result rfl (by decide) body fun s h => highHalf hd (h.trans (BitVec.setWidth_eq _))

theorem subhnExec (hd : d ≤ 31) (hn : n ≤ 31) (hm : m ≤ 31) (hp : p = 0 ∨ p = 1) : Refines Eq
    (Functions.execute_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow d 64 (k : Nat) w m n p r s)
    (ArmPilot.execute_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow d 64 k w m n p r s) := by
  by_cases c : s = true ∧ r = false ∧ w = 16 ∧ k = 4
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := c
    rcases hp with rfl | rfl <;> (body; widths; go)
    · refine lowLanes hd rfl ?_; intro i hi s
      simp (disch := fit) only [sail, elem_read', elem_set', rshr, pure_bind, Bool.false_eq_true, ite_false]
      exact Puts.pure rfl rfl (difference _ _)
    · refine highLanes hd rfl ?_; intro i hi s
      simp (disch := fit) only [sail, elem_read', elem_set', rshr, pure_bind, Bool.false_eq_true, ite_false]
      exact Puts.pure rfl rfl (difference _ _)
  · body; widths; go
    all_goals exact absurd (by simp_all) c

omit [Hooks] [El0] in
theorem bit (x : BitVec w) (i : Nat) : (Sail.BitVec.join1 [Sail.BitVec.access x i] == 1#1) = x.getLsbD i := by
  rw [access]
  have : x.extractLsb' i 1 = .ofBool (x.getLsbD i) := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; obtain rfl : j = 0 := by omega
    simp
  rw [this]; cases x.getLsbD i <;> rfl

omit [Hooks] [El0] in
theorem polynomial (x y : BitVec w) : (Functions.PolynomialMult x y).setWidth (2 * w) = ArmPilot.PolynomialMult x y := by
  show BitVec.setWidth (2 * w) (Id.run (forIn ({ start := 0, stop := (w : Int) - 1, step := 1, step_pos := by decide } : Sail.IntRange) (0 : BitVec (w + w))
    fun i s => pure (.yield (if (Sail.BitVec.join1 [Sail.BitVec.access x i.nat!] == 1#1) = true then s ^^^ (y.setWidth (w + w)) <<< i else s)))) = _
  rw [loop _ w rfl]
  simp only [List.forIn_pure_yield_eq_foldl, Id.run_pure, ArmPilot.PolynomialMult, List.foldl_map]
  suffices ∀ (l : List Nat) (a : BitVec (w + w)), BitVec.setWidth (2 * w) (l.foldl (fun s i =>
      if (Sail.BitVec.join1 [Sail.BitVec.access x (Int.ofNat i).nat!] == 1#1) = true then s ^^^ (y.setWidth (w + w)) <<< Int.ofNat i else s) a) =
      l.foldl (fun acc i => if x.getLsbD i = true then acc ^^^ BitVec.setWidth (2 * w) y <<< i else acc) (a.setWidth (2 * w)) from
    (this _ 0).trans (by simp)
  intro l a
  induction l generalizing a with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    congr 1
    show BitVec.setWidth (2 * w) (if (Sail.BitVec.join1 [Sail.BitVec.access x i] == 1#1) = true then a ^^^ (y.setWidth (w + w)) <<< i else a) = _
    rw [bit]; split
    · apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp [hj, show j < w + w by omega]
    · rfl

theorem pmullExec (hd : d ≤ 31) (hn : n ≤ 31) (hm : m ≤ 31) (hp : p = 0 ∨ p = 1) (h : (w, k) ∈ [(8, 8), (64, 1)]) : Refines Eq
    (Functions.execute_aarch64_instrs_vector_arithmetic_binary_disparate_mul_poly d 64 (k : Nat) w m n p)
    (ArmPilot.execute_aarch64_instrs_vector_arithmetic_binary_disparate_mul_poly d 64 k w m n p) := by
  simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · body; widths; go
    refine V_setLanes (w := 16) (k := 8) hd (by simp) (by decide) (by decide) rfl ?_; intro i hi s
    simp (disch := fit) only [sail, elem_read', pure_bind]
    refine Refines.setElement (by omega) (by simp; omega) (by decide) ?_
    exact Puts.pure rfl rfl ((BitVec.setWidth_eq _).symm.trans (polynomial _ _))
  · body; widths; go
    refine V_setLanes (w := 128) (k := 1) hd (by simp) (by decide) (by decide) rfl ?_; intro i hi s
    simp (disch := fit) only [sail, elem_read', pure_bind]
    refine Refines.setElement (by omega) (by simp; omega) (by decide) ?_
    exact Puts.pure rfl rfl ((BitVec.setWidth_eq _).symm.trans (polynomial _ _))

def isNarrow : ArmPilot.Fields → Bool
  | .subhn .. | .pmull .. => true
  | _ => false

theorem narrow : ∀ f, isNarrow f → Form f := by
  intro f c; cases f <;> first
    | exact absurd c Bool.false_ne_true
    | form fields size Q by [subhnExec, pmullExec]

end Trial
