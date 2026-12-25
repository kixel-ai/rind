module
public import Trial.Vector
@[expose] public section

/-! SVE's exclusive or and rotate, the one form whose vectors are as long as the machine's. -/

namespace Trial
open Armv9
set_option maxHeartbeats 200000
set_option autoImplicit true

variable [Hooks] [El0]

/-- The vector length, which stays what it is for the rest of the instruction. -/
theorem Refines.vectorLength {R : α → β → Prop} {f : Int → Armv9.SailM α} {q : Nat → ArmPilot.SailM β}
    (k : ∀ v ∈ [128, 256, 512, 1024, 2048], Refines R (f (v : Nat)) (atVL v (q v))) :
    Refines R (Functions.CurrentVL_read () >>= f) (ArmPilot.CurrentVL_read () >>= q) := by
  intro σ m b m' rel ok
  obtain ⟨v, σ₁, run, e, rel₁⟩ := CurrentVL_read σ m _ m rel rfl
  subst e
  obtain ⟨a, σ₂, run₂, r₂, rel₂⟩ := k m.vl.bits (by cases m.vl <;> simp [ArmPilot.VL.bits]) σ₁ m b m' rel₁ (by
    show (if m.vl.bits = m.vl.bits then q m.vl.bits else ArmPilot.reject) m = _
    rw [ite_eq_left (c := _ = _) rfl]; exact ok)
  exact ⟨a, σ₂, by simp [Bind.bind, EStateM.bind, run, run₂], r₂, rel₂⟩

theorem atVL_reject : Refines R p (atVL w ArmPilot.reject) := Refines.never fun m => by
  simp only [atVL, ArmPilot.CurrentVL_read, Bind.bind, StateT.bind, Option.bind]; split <;> rfl

theorem atVL_rejects {f : α → ArmPilot.SailM β} : Refines R p (atVL w (ArmPilot.reject >>= f)) := Refines.never fun m => by
  simp only [atVL, ArmPilot.CurrentVL_read, Bind.bind, StateT.bind, Option.bind]; split <;> rfl

/-- A read of a whole register. -/
theorem Refines.whole (sve : Cpu.has .FEAT_SVE2) {R : α → β → Prop} {f : BitVec w → Armv9.SailM α} {q : BitVec w → ArmPilot.SailM β} {r : Nat} (hr : r ≤ 31)
    (k : ∀ v, Refines R (f v) (atVL w (q v))) : Refines R (Functions.Z_read r w >>= f) (atVL w (ArmPilot.V_read r w >>= q)) := by
  have : atVL w (ArmPilot.V_read r w >>= q) = atVL w (ArmPilot.V_read r w) >>= fun v => atVL w (q v) := by
    funext m
    show (if w = m.vl.bits then ArmPilot.V_read r w >>= q else ArmPilot.reject) m =
      ((if w = m.vl.bits then ArmPilot.V_read r w else ArmPilot.reject) m).bind fun a => atVL w (q a.1) a.2
    by_cases h : w = m.vl.bits
    · rw [ite_eq_left h, ite_eq_left h]
      show q _ m = (if w = m.vl.bits then q _ else ArmPilot.reject) m
      rw [ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]; rfl
  rw [this]
  exact (Z_read sve hr).bind fun _ _ e => e ▸ k _

theorem xarLongExec (sve : Cpu.has .FEAT_SVE2) (hd : d ≤ 31) (hm : m ≤ 31) (hv : V ∈ [128, 256, 512, 1024, 2048]) {r' : Int} (e : r' = ((r : Nat) : Int)) : Refines Eq
    (Functions.execute_XAR_Z_ZZI__ V d 32 m r') (atVL V (ArmPilot.execute_XAR_Z_ZZI__ V d 32 m r)) := by
  subst e
  obtain ⟨k, pos, rfl⟩ : ∃ k, 0 < k ∧ V = k * 32 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    exact ⟨V / 32, by omega, by omega⟩
  body
  refine Refines.skip (SVEEnabled sve) fun _ _ => ?_
  refine Refines.whole sve hd fun _ => Refines.whole sve hm fun _ => ?_
  refine Refines.skip undefinedBits fun _ _ => ?_
  have K : ((k * 32 : Nat) : Int).ediv ((32 : Nat) : Int) = k := by show ((k * 32 : Nat) : Int) / 32 = k; omega
  have K' : k * 32 / 32 = k := by omega
  rename_i a b _ _
  dsimp only
  simp only [K, bind_assoc, pure_bind]
  rw [loop _ k rfl]
  refine Refines.lanes (w := 32) (k := k) (fun e => ArmPilot.ROR (a.extractLsb' (e * 32) 32 ^^^ b.extractLsb' (e * 32) 32) r) (fun s => s) rfl pos ?_ ?_
  · intro i hi s
    simp (disch := fit) only [sail, elem_read', elem_set', pure_bind, ror]
    rw [assert_pure (by simp), pure_bind]
    exact Puts.pure rfl rfl rfl
  · intro s e; subst e; rw [K']; exact Z_set hd

omit [Hooks] [El0] in
theorem rotation : ∀ t : BitVec 4, t ≤ 7#4 → ∀ i : BitVec 3, (t ++ i).toNat ≤ 64 := by decide

theorem xar : Form (.xar tszh tszl imm3 Zm Zdn) := by
  refine Form.of rfl ?_; decoders; subst_vars
  refine Refines.vectorLength fun v hv => ?_
  refine Refines.skip (HaveSVE2 (by assumption)) ?_; intro _ e; subst e
  refine Refines.skip HaveSME fun _ _ => ?_
  fields tszh tszl <;> simp (decide := true) only [BitVec.reduceAppend] <;> closed <;> tidy
  all_goals try exact atVL_reject
  all_goals try exact atVL_rejects
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl <;> closed <;> tidy
  all_goals exact xarLongExec (by assumption) (below _) (below _) (by simp) (by
    have := rotation 4#4 (by decide) imm3; have := rotation 5#4 (by decide) imm3
    have := rotation 6#4 (by decide) imm3; have := rotation 7#4 (by decide) imm3; omega)

end Trial
