module
public import Trial.Vector
@[expose] public section

/-! Table lookups. -/

namespace Trial
open Armv9
set_option maxHeartbeats 1000000
set_option autoImplicit true

theorem update_same (v : BitVec D) (lo w : Nat) (h : lo + w ≤ D) : Sail.BitVec.updateSubrange' v lo w (v.extractLsb' lo w) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [update_getLsbD _ _ _ h]; split
  · next c => simp [show j - lo < w by omega, show lo + (j - lo) = j by omega]
  · rfl

theorem fmod_next [Hooks] (a : Nat) : Functions.fmod_int ((a : Int) + 1) 32 = (((a + 1) % 32 : Nat) : Int) := by
  unfold Functions.fmod_int Functions.fdiv_int
  simp only [Int.reduceLT, decide_false, Bool.and_false, Bool.false_eq_true, ite_false, Int.reduceGT, decide_true, Bool.and_true, decide_eq_true_eq]
  rw [ite_eq_right (c := ((a : Int) + 1) < 0) (by omega), Int.tdiv_eq_ediv_of_nonneg (by omega)]
  omega

/-- A byte of a table is a byte of one of its registers. -/
theorem table_byte (t : BitVec N) (i : Nat) : t.extractLsb' (i * 8) 8 = (t.extractLsb' (i / 16 * 128) 128).extractLsb' (i % 16 * 8) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp [hj, show i % 16 * 8 + j < 128 by omega, show i / 16 * 128 + (i % 16 * 8 + j) = i * 8 + j by omega]

theorem lookup {t : BitVec N} {z : Nat → BitVec 2048} (h : ∀ j < c, t.extractLsb' (j * 128) 128 = (z ((n + j) % 32)).setWidth 128) (hx : x < 16 * c) :
    t.extractLsb' (x * 8) 8 = ((z ((n + x / 16) % 32)).setWidth 128).extractLsb' (x % 16 * 8) 8 := by
  rw [table_byte, h _ (by omega)]

section
variable [Hooks] [El0]

/-- A register Sail reads and the slice takes from the state it looks at later. -/
theorem Refines.look {R : α → β → Prop} {f : BitVec w → Armv9.SailM α} {q : ArmPilot.Machine → ArmPilot.SailM β} {r : Nat} (hr : r ≤ 31)
    (hw : w ∈ [8, 16, 32, 64, 128])
    (k : ∀ v, Refines R (f v) (get >>= fun s => if (s.z r).setWidth w = v then q s else ArmPilot.reject)) :
    Refines R (Functions.V_read r w >>= f) (get >>= q) := by
  intro σ m b m' rel ok
  obtain ⟨v, σ₁, run, e, rel₁⟩ := V_read hr hw σ m _ m rel rfl
  subst e
  obtain ⟨a, σ₂, run₂, r₂, rel₂⟩ := k ((m.z r).setWidth w) σ₁ m b m' rel₁ (by
    show (if (m.z r).setWidth w = (m.z r).setWidth w then q m else ArmPilot.reject) m = _
    rw [ite_eq_left (c := _ = _) rfl]; exact ok)
  exact ⟨a, σ₂, by simp [Bind.bind, EStateM.bind, run, run₂], r₂, rel₂⟩

theorem Refines.looked {R : α → β → Prop} {q : ArmPilot.Machine → ArmPilot.SailM β} (k : ∀ s, Refines R p (q s)) : Refines R p (get >>= q) := by
  intro σ m b m' rel ok
  exact k m σ m b m' rel ok

theorem Refines.known {R : α → β → Prop} {c : Prop} [Decidable c] (h : c → Refines R p q) : Refines R p (if c then q else ArmPilot.reject) := by
  split
  · exact h ‹_›
  · exact .reject

omit [Hooks] [El0] in
/-- The slice's read before that look is part of it. -/
theorem read_get (q : BitVec w → ArmPilot.Machine → ArmPilot.SailM β) :
    (ArmPilot.V_read r w >>= fun v => get >>= q v) = get >>= fun s => q ((s.z r).setWidth w) s := rfl

/-- One byte of the result: a byte of the table, or what it was. -/
theorem lookupStep {st : Int × BitVec D} {t : BitVec N} {z : Nat → BitVec 2048} {old : BitVec D} {x : BitVec 8} {C : Int} {C' : Nat} (c : Nat)
    (hN : c * 128 = N) (hC : C = (16 * c : Nat)) (hC' : C' = 16 * c)
    (hi : (i + 1) * 8 ≤ D) (table : ∀ j < c, t.extractLsb' (j * 128) 128 = (z ((n + j) % 32)).setWidth 128)
    (keep : st.2.extractLsb' (i * 8) 8 = old.extractLsb' (i * 8) 8) :
    Puts ((if decide ((x.toNat : Int) < C) = true then Functions.Elem_read t (x.toNat : Int) 8 >>= fun y => Functions.Elem_set st.2 (i : Int) 8 y
        else pure st.2) >>= fun result => pure (.yield ((x.toNat : Int), result))) (fun s => s.2) st.2 (i * 8) 8
      (if x.toNat < C' then ((z ((n + x.toNat / 16) % 32)).setWidth 128).extractLsb' (x.toNat % 16 * 8) 8 else old.extractLsb' (i * 8) 8) := by
  subst hC hC'
  by_cases h : x.toNat < 16 * c
  · rw [ite_eq_left (decide_eq_true (by omega)), ite_eq_left h, elem_read' _ _ (by omega) (by simp; omega) (by decide), pure_bind,
      elem_set' _ _ _ (by omega) (by simp; omega) (by decide), pure_bind]
    exact Puts.pure rfl rfl (lookup table h)
  · rw [ite_eq_right (by rw [decide_eq_true_eq]; omega), ite_eq_right h, pure_bind]
    exact Puts.pure (x' := st.2.extractLsb' (i * 8) 8) (update_same _ _ _ (by omega)).symm rfl keep

theorem tableExec (hd : d ≤ 31) (hn : n ≤ 31) (hm : m ≤ 31) (hr : regs ∈ [1, 2, 3, 4]) (h : Shape D 8 k) : Refines Eq
    (Functions.execute_aarch64_instrs_vector_transfer_vector_table d D k tbl m n regs)
    (ArmPilot.execute_aarch64_instrs_vector_transfer_vector_table d D k tbl m n regs) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  shape h
  rcases hr with rfl | rfl | rfl | rfl <;> cases tbl <;> go <;> widths <;> unroll <;>
    try simp only [fmod_next, read_get, Nat.mod_add_mod, Nat.add_assoc, Nat.reduceAdd]
  all_goals
    repeat refine Refines.look (by omega) (by first | assumption | simp) fun _ => ?_
    refine Refines.looked fun s => ?_
    repeat (refine Refines.known fun h => ?_; subst h)
    rw [← range_list, loop _ k rfl]
    refine Refines.lanesKeep (w := 8) _ (fun s => s.2) ‹_› ‹_› ?_ fun _ e => V_set' hd ‹_› e
    intro i hi st keep
    simp (disch := fit) only [elem_read', pure_bind, Int.toNat_natCast]
    dsimp only at keep
    first
      | with_reducible refine lookupStep 1 (by decide) (by decide) (by decide) (by omega) ?_ ?keep
      | with_reducible refine lookupStep 2 (by decide) (by decide) (by decide) (by omega) ?_ ?keep
      | with_reducible refine lookupStep 3 (by decide) (by decide) (by decide) (by omega) ?_ ?keep
      | with_reducible refine lookupStep 4 (by decide) (by decide) (by decide) (by omega) ?_ ?keep
    case keep => exact keep
    intro j hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> first
      | omega
      | (closed; simp only [Nat.add_zero, Nat.mod_eq_of_lt (show n < 32 by omega), update, Sail.BitVec.updateSubrange']; bv_decide)

def isTable : ArmPilot.Fields → Bool
  | .tbl .. | .tbx .. => true
  | _ => false

theorem table : ∀ f, isTable f → Form f := by
  intro f c; cases f <;> first
    | exact absurd c Bool.false_ne_true
    | form fields len Q by [tableExec]

end

end Trial
