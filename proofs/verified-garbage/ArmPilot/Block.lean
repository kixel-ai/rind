module
public import ArmPilot.Pilot
public import RindIsa.Rust

@[expose] public section
namespace ArmPilot
open VG Rind.AArch64

/-- Execute the emitted words in order. Only used for fall-through blocks and their final RET. -/
def sailBlock (ws : List Nat) (a : Machine) : Option Machine :=
  ws.foldlM (fun b w => step execute (.ofNat 32 w) b) a

/-- Ordinary single-word instructions whose leakage already lists each Sail access.
SP-relative VG transfers require a separate alignment invariant. -/
def Direct (i : Instr) : Prop :=
  RindRefines execute i ∧ (∀ a, Ready i a) ∧ (∀ xs, accesses i xs = xs) ∧
    ∀ o acc, layoutInstr o acc i = i.encode.map fun w => (acc.1 ++ w, acc.2)

/-- Lift successful model executions to the actual layout, including the incoming trace prefix. -/
theorem directBlock (is : List Instr) (scope : ∀ i ∈ is, Direct i)
    (s u : State) (a : Machine) (t : List Leak) (rel : RindRelated s a)
    (ok : execBlock isa is s = some (u, t)) :
    ∃ ws b xs, (∀ o acc, is.foldlM (layoutInstr o) acc = some (acc.1 ++ ws, acc.2)) ∧
      sailBlock ws a = some b ∧ RindRelated u b ∧ t = xs.map Leak.addr ∧
      Effects a b xs (a.pc + BitVec.ofNat 64 (is.length * 4)) := by
  induction is generalizing s a t with
  | nil =>
    simp only [execBlock, Option.some.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, rfl⟩ := ok
    exact ⟨[], a, [], by simp, rfl, rel, rfl, rfl, rfl, by simp, by simp⟩
  | cons i is ih =>
    obtain ⟨⟨w, enc, run⟩, ready, trace, emit⟩ := scope i (by simp)
    rw [execBlock] at ok
    cases e : exec i s with
    | none => simp [e] at ok
    | some m =>
      simp only [e, Option.map_eq_some_iff, Prod.mk.injEq] at ok
      obtain ⟨⟨v, ts⟩, tail, rfl, rfl⟩ := ok
      obtain ⟨b, hb, rb, eb⟩ := run s a m rel (ready a) e
      obtain ⟨ws, c, xs, layout, steps, rc, leaks, ec⟩ :=
        ih (fun j hj => scope j (List.mem_cons_of_mem _ hj)) m b ts rb tail
      refine ⟨w.toNat :: ws, c, addrs i s ++ xs, ?_, ?_, rc, ?_,
        ec.x18.trans eb.x18, ec.vl.trans eb.vl, ?_, ?_⟩
      · intro o acc
        simp [emit, enc, layout]
      · simp [sailBlock, hb] at steps ⊢
        exact steps
      · rw [leaks, List.map_append]
      · rw [ec.pc, eb.pc, List.length_cons, Nat.succ_mul, Nat.add_comm, BitVec.ofNat_add,
          ← BitVec.add_assoc]
        rfl
      · rw [ec.trace, eb.trace, trace, List.append_assoc]

/-- Embedding the VG block threads x29 unchanged and preserves its complete trace. -/
theorem embedBlock (is : List AArch64.Instr) (s u : AArch64.State) (fp : BitVec 64)
    (t : List Leak) (ok : execBlock AArch64.isa is s = some (u, t)) :
    execBlock isa (is.map Instr.vg) ⟨s, fp⟩ = some (⟨u, fp⟩, t) := by
  induction is generalizing s t with
  | nil =>
    simp only [execBlock, Option.some.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, rfl⟩ := ok
    rfl
  | cons i is ih =>
    rw [execBlock] at ok
    cases e : AArch64.exec i s with
    | none => simp [e] at ok
    | some m =>
      simp only [e, Option.map_eq_some_iff, Prod.mk.injEq] at ok
      obtain ⟨⟨v, ts⟩, tail, rfl, rfl⟩ := ok
      simp only [List.map_cons, execBlock, exec, e, Option.map_some, ih m ts tail]
      rfl

/-- Use the original VG execution directly. The embedded layout uses VG's own encoder. -/
theorem vgBlock (is : List AArch64.Instr) (scope : ∀ i ∈ is, Direct (.vg i))
    {s u : AArch64.State} {a : Machine} {t : List Leak} (rel : Related s a)
    (ok : execBlock AArch64.isa is s = some (u, t)) :
    ∃ ws b xs, layoutBlock (is.map Instr.vg) 0 = some (ws, []) ∧
      sailBlock ws a = some b ∧ t = xs.map Leak.addr ∧
      VGEffects u a b xs (a.pc + BitVec.ofNat 64 (is.length * 4)) := by
  have direct : ∀ i ∈ is.map Instr.vg, Direct i := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    exact scope j hj
  obtain ⟨ws, b, xs, emit, steps, rb, leaks, effects⟩ :=
    directBlock _ direct _ _ a t ⟨rel, rfl⟩ (embedBlock is s u (a.x 29) t ok)
  rw [List.length_map] at effects
  exact ⟨ws, b, xs, emit 0 ([], []), steps, leaks, rb.toRelated, effects, rb.fp⟩

/-- Execute the exact function image through RET. Its destination is the final link register. -/
theorem directFunction (is : List Instr) (scope : ∀ i ∈ is, Direct i)
    {s u : State} {a : Machine} {t : List Leak} (rel : RindRelated s a)
    (ok : Exec isa (.block is) s t u) :
    ∃ ws b xs, function (.block is) = some (ws, []) ∧ sailBlock ws a = some b ∧
      RindRelated u b ∧ t = xs.map Leak.addr ∧ Effects a b xs (u.vg.gpr .x30) := by
  cases ok with
  | block run =>
    obtain ⟨ws, b, xs, layout, steps, rb, leaks, effects⟩ := directBlock is scope s u a t rel run
    have body : functionBody (.block is) = some (ws, []) := layout 0 ([], [])
    refine ⟨_, { b with pc := b.x 30 }, xs, (ret_layout _ body).1, ?_,
      ⟨⟨rb.gpr, rb.sp, rb.nzcv, rb.dit, rb.low, rb.mem⟩, rb.fp⟩, leaks,
      effects.x18, effects.vl, rb.gpr .x30, effects.trace⟩
    unfold sailBlock at steps ⊢
    rw [List.foldlM_append, steps]
    rfl

/-- The compiler's 32-byte conditional copy, including its stack spill and return. -/
theorem armCopy {s u : State} {a : Machine} {t : List Leak} (rel : RindRelated s a)
    (ok : Exec isa Rind.Rust.armCopy s t u) :
    ∃ ws b xs, function Rind.Rust.armCopy = some (ws, []) ∧ sailBlock ws a = some b ∧
      RindRelated u b ∧ t = xs.map Leak.addr ∧ Effects a b xs (u.vg.gpr .x30) := by
  refine directFunction _ ?_ rel ok
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  all_goals
    refine ⟨?_, fun _ => trivial, fun _ => rfl, fun _ _ => rfl⟩
    first
    | exact (pilot _ (by decide) (by simp only [Legal] <;> decide)).2
    | exact rindPilot _ (by decide) (by simp only [RindLegal] <;> decide)

/-- Transfer a two-run address guarantee to the emitted copy, allowing different trace prefixes. -/
theorem armCopy_leakage {pre pub} (ct : ConstantTime isa pre pub Rind.Rust.armCopy)
    {s₁ s₂ u₁ u₂ : State} {a₁ a₂ : Machine} {t₁ t₂ : List Leak}
    (p₁ : pre s₁) (p₂ : pre s₂) (same : pub s₁ s₂)
    (r₁ : RindRelated s₁ a₁) (r₂ : RindRelated s₂ a₂)
    (e₁ : Exec isa Rind.Rust.armCopy s₁ t₁ u₁) (e₂ : Exec isa Rind.Rust.armCopy s₂ t₂ u₂) :
    ∃ ws b₁ b₂ xs, function Rind.Rust.armCopy = some (ws, []) ∧
      sailBlock ws a₁ = some b₁ ∧ sailBlock ws a₂ = some b₂ ∧
      b₁.trace = a₁.trace ++ xs ∧ b₂.trace = a₂.trace ++ xs := by
  obtain ⟨ws, b₁, xs, enc, run₁, _, l₁, f₁⟩ := armCopy r₁ e₁
  obtain ⟨ws', b₂, ys, enc', run₂, _, l₂, f₂⟩ := armCopy r₂ e₂
  have eq := ct _ _ _ _ _ _ p₁ p₂ same e₁ e₂
  rw [l₁, l₂] at eq
  have words : ws = ws' := congrArg Prod.fst (Option.some.inj (enc.symm.trans enc'))
  have trace : xs = ys := (List.map_inj_right (f := Leak.addr) (fun _ _ h => Leak.addr.inj h)).mp eq
  subst ws' ys
  exact ⟨ws, b₁, b₂, xs, enc, run₁, run₂, f₁.trace, f₂.trace⟩

end ArmPilot
