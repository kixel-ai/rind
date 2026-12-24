module
public import Aeneas
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-!
# What the proofs assume of `LazyBox`

`LazyBox` (`rind/src/low/generic/lazy_box.rs`) is one `AtomicPtr`, which Aeneas
cannot translate, and the five methods over it. x86_64's `LazyVgKey` keeps
verified-garbage's AES-GCM context in one, and Aeneas translates the rest of
that cell. `Contract` is all a proof may use of the type and its methods, as
`Rind.ReuseCache.TypesExternal`'s is of `ReuseCache`.

`Owns c P` is the invariant of a box: every value its uses publish satisfies
`P`, so a value any use borrows does too, whatever other threads do meanwhile.
A use's theorem has to prove that the value it publishes satisfies the box's
`P`, and no rule weakens `P`.

**Each box must have one `P`, and the contract cannot say so.** The
translation passes `&self` by value and returns nothing for it, so one Lean
value stands for a box before and after every use, and a new one takes any
`P`. So `Owns`, the contract, and the theorems here that name them are
private. Only a module that defines the one invariant of an owner's box imports them,
as `admin/lean-modules` checks, and it does not expose the invariant's body:

| Owner | What it keeps | Invariant |
| --- | --- | --- |
| x86_64's `LazyVgKey` | the context `VgKey::new` makes for the key beside it | `VgCellFor`, in `Rind.X86_64.VgAesGcm` |

`contract` is opaque and no axiom: Lean checks that something meets it, and
no proof can see what. That rind's five methods meet it is assumed.
`admin/loom` checks it of the Rust file itself, in every order the steps of
two threads can take under the C11 memory model.
-/

namespace rind.lazyBox

/-- `LazyBox` and its methods. -/
public structure Steps where
  /-- `LazyBox`. -/
  Cell : Type → Type
  empty (T : Type) : Result (Cell T)
  full {T : Type} : T → Result (Cell T)
  get {T : Type} : Cell T → Result (Option T)
  publish {T : Type} : Cell T → T → Result T
  clear {T : Type} : Cell T → Result (Cell T)

/-- What `LazyBox`'s methods promise each use, for any `P`. Nothing is said of
`clear`, which wipes what no proof observes. -/
structure Contract extends Steps where
  /-- Every value the box's uses publish satisfies the predicate. -/
  Owns {T : Type} : Cell T → (T → Prop) → Prop
  /-- A box nothing is published to takes any invariant. Its uses must then
  all be given the same one, which nothing here can require. -/
  empty_spec (T : Type) : ∃ c, empty T = ok c ∧ ∀ P, Owns c P
  /-- A box made with a value keeps that one. -/
  full_spec {T : Type} (P : T → Prop) (v : T) (hv : P v) : full v ⦃ c => Owns c P ⦄
  /-- A borrowed value is one a use published. -/
  get_spec {T : Type} (P : T → Prop) (c : Cell T) (hc : Owns c P) : get c ⦃ r => ∀ v, r = some v → P v ⦄
  /-- A use may publish only a value satisfying the invariant, and borrows
  that one or another use's. -/
  publish_spec {T : Type} (P : T → Prop) (c : Cell T) (v : T) (hc : Owns c P) (hv : P v) :
    publish c v ⦃ r => P r ⦄

/-- `LazyBox`'s methods. The value shows only that the contract can be met, by
a box that keeps what it was made with. -/
opaque contract : Contract := {
  Cell := Option
  Owns := fun c P => ∀ v, c = some v → P v
  empty := fun _ => ok none
  full := fun v => ok (some v)
  get := fun c => ok c
  publish := fun _ v => ok v
  clear := fun _ => ok none
  empty_spec := fun _ => ⟨none, rfl, fun _ _ h => nomatch h⟩
  full_spec := fun _ _ hv => (WP.spec_ok _).2 fun _ h => Option.some.inj h ▸ hv
  get_spec := fun _ _ hc => (WP.spec_ok _).2 hc
  publish_spec := fun _ _ _ _ hv => (WP.spec_ok _).2 hv }

/-- `contract`'s methods, which its importers see without what it promises. -/
public def steps : Steps := contract.toSteps

/-- Every value `c`'s uses publish satisfies `P`. -/
abbrev Owns {T : Type} (c : steps.Cell T) (P : T → Prop) : Prop := contract.Owns c P

/-- `LazyBox::empty` returns. -/
public theorem empty_ok (T : Type) : ∃ c, steps.empty T = ok c :=
  (contract.empty_spec T).imp fun _ h => h.1

theorem Owns.empty {T : Type} {c : steps.Cell T} (h : steps.empty T = ok c) (P : T → Prop) : Owns c P := by
  obtain ⟨c', h', hc⟩ := contract.empty_spec T
  have e : (ok c' : Result (steps.Cell T)) = ok c := h'.symm.trans h
  exact (ok.injEq _ _).mp e ▸ hc P

theorem full_spec {T : Type} (P : T → Prop) (v : T) (hv : P v) : steps.full v ⦃ c => Owns c P ⦄ :=
  contract.full_spec P v hv

theorem Owns.get {T : Type} {P : T → Prop} {c : steps.Cell T} (hc : Owns c P) :
    steps.get c ⦃ r => ∀ v, r = some v → P v ⦄ :=
  contract.get_spec P c hc

theorem Owns.publish {T : Type} {P : T → Prop} {c : steps.Cell T} (hc : Owns c P) {v : T} (hv : P v) :
    steps.publish c v ⦃ r => P r ⦄ :=
  contract.publish_spec P c v hc hv

end rind.lazyBox

/-- `low::generic::lazy_box::LazyBox`. -/
public abbrev rind.low.generic.lazy_box.LazyBox : Type → Type := rind.lazyBox.steps.Cell

namespace rind.low.generic.lazy_box.LazyBox

public abbrev empty := rind.lazyBox.steps.empty
public abbrev full {T : Type} := rind.lazyBox.steps.full (T := T)
public abbrev get {T : Type} := rind.lazyBox.steps.get (T := T)
public abbrev publish {T : Type} := rind.lazyBox.steps.publish (T := T)
public abbrev clear {T : Type} := rind.lazyBox.steps.clear (T := T)

end rind.low.generic.lazy_box.LazyBox
