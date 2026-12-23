module
public import Kraken.OmniSemantics
public import RindIsa.Drop
@[expose] public section

/-!
# Path exploration for release drop glue

`explore` follows every path of a symbolic machine for a bounded number of
steps and collects the memory effects of each. It knows no ISA: each one
supplies a symbolic step and proves `Sound` over its audited semantics,
`rind.drop.aarch64` over sail-arm and `rind.drop.x86_64` over Kraken. Both
machines run as Kraken's `Eventually`, which holds only if every outcome the
semantics allows is covered.
-/

namespace Rind.Drop

theorem run_whole (v : Nat → VG.Mem) (p : VG.Addr) (m : VG.Mem) (n : Nat) :
    run v p m [.wipe [] 0 (.const n)] = Rind.Zero.wipe m p n := by
  funext a
  change (if (a - (p + 0#64)).toNat < n then 0 else m a) = _
  rw [BitVec.add_zero]
  rfl

/-- What a symbolic step finds: the states that between them cover the
machine's next ones, or the end of the path and the effects it had. -/
inductive Next (σ : Type) where
  | go (next : List σ)
  | done (effects : List Effect)

/-- The effects of every path from a state, or `none` if a path reaches code
`step` refuses or runs out of fuel. -/
def explore {σ : Type} (step : σ → Option (Next σ)) : Nat → σ → Option (List (List Effect))
  | 0, _ => none
  | n + 1, s => (step s).bind fun
    | .done es => some [es]
    | .go ss => (ss.mapM (explore step n)).map List.flatten

/-- `step` covers a machine: from any machine state `s` describes, the machine
reaches one that some next state describes, or one with the path's effects. -/
def Sound {σ M : Type} (trans : M → (M → Prop) → Prop) (step : σ → Option (Next σ))
    (rel : σ → M → Prop) (post : List Effect → M → Prop) : Prop :=
  ∀ s m, rel s m →
    (∀ ss, step s = some (.go ss) → Eventually trans (fun m' => ∃ s' ∈ ss, rel s' m') m) ∧
    ∀ es, step s = some (.done es) → Eventually trans (post es) m

theorem mem_of_mapM {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ∀ x ∈ xs, ∃ y ∈ ys, f x = some y
  | [], _, _, _, h => by cases h
  | x :: xs, ys, e, a, h => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at e
    obtain ⟨y, hy, zs, hzs, rfl⟩ := e
    cases h with
    | head => exact ⟨y, .head _, hy⟩
    | tail _ h =>
      obtain ⟨z, hz, eq⟩ := mem_of_mapM hzs a h
      exact ⟨z, .tail _ hz, eq⟩

/-- Every machine a state describes ends with the effects of a path `explore`
found. -/
theorem Sound.explore {σ M : Type} {trans : M → (M → Prop) → Prop} {step : σ → Option (Next σ)}
    {rel : σ → M → Prop} {post : List Effect → M → Prop} (sound : Sound trans step rel post) :
    ∀ {n : Nat} {s : σ} {m : M} {paths : List (List Effect)}, explore step n s = some paths →
      rel s m → Eventually trans (fun m' => ∃ es ∈ paths, post es m') m
  | 0, _, _, _, e, _ => by cases e
  | n + 1, s, m, paths, e, r => by
    simp only [Drop.explore, Option.bind_eq_some_iff] at e
    obtain ⟨next, he, e⟩ := e
    cases next with
    | done es =>
      cases e
      exact eventually_weaken _ _ _ _ (fun _ h => ⟨es, .head _, h⟩) ((sound s m r).2 es he)
    | go ss =>
      obtain ⟨found, hf, rfl⟩ := Option.map_eq_some_iff.mp e
      refine eventually_trans _ _ _ _ ((sound s m r).1 ss he) ?_
      rintro m' ⟨s', hs, r'⟩
      obtain ⟨ps, hp, e'⟩ := mem_of_mapM hf s' hs
      refine eventually_weaken _ _ _ _ ?_ (sound.explore e' r')
      rintro _ ⟨es, mem, h⟩
      exact ⟨es, List.mem_flatten.mpr ⟨ps, hp, mem⟩, h⟩

/-- The distinct paths, as admin/drop-glue lists them. -/
def paths {σ : Type} (step : σ → Option (Next σ)) (fuel : Nat) (s : σ) : Option (List (List Effect)) :=
  (explore step fuel s).map List.eraseDups

/-- A certificate whose paths are the ones found from its entry is what every
run does to the value: its span ends wiped and nothing else changes. -/
theorem Sound.wipes {σ M : Type} {trans : M → (M → Prop) → Prop} {step : σ → Option (Next σ)}
    {rel : σ → M → Prop} {post : List Effect → M → Prop} (sound : Sound trans step rel post)
    {n : Nat} {s : σ} {m : M} {g : Glue} (found : paths step n s = some g.paths) (r : rel s m) :
    Eventually trans (fun m' => ∃ es ∈ g.paths, post es m') m := by
  obtain ⟨all, e, eq⟩ := Option.map_eq_some_iff.mp found
  refine eventually_weaken _ _ _ _ ?_ (sound.explore e r)
  rintro _ ⟨es, mem, h⟩
  exact ⟨es, eq ▸ List.mem_eraseDups.mpr mem, h⟩

end Rind.Drop
