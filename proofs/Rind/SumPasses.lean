module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result

/-!
# The public sums' pass loop

Aeneas's model of `Iterator` lacks the `map`, `peekable`, `size_hint`,
`by_ref`, and `take` that `sum_passes` calls on the iterator it takes
generically, so the translation leaves it opaque and this file models it by
hand, quoting its Rust, which `admin/prove` checks against the source. Each
target's `FunsExternal` instantiates the model with the translated
`SumPass` instance and the caller's iterator, so each group's proof reaches
its translated `term`, `carry`, and `pass`.

`size_hint` and `with_capacity` only size the scratch, so the model leaves
them out, and `clear` with the two `extend`s builds each pass's terms afresh.
`extend` draws from `take` until it has `SUM_PASS` terms or the iterator runs
out, as `Ops.take` does; whether it calls `next` or folds, it draws the same
items, since the callers' iterators draw nothing else.

```rust
pub(crate) const SUM_PASS: usize = 128;

pub(crate) trait SumPass {
    /// The points summed.
    type Point;
    /// Their scalars.
    type Scalar;
    /// A point and its scalar, as a pass reads them.
    type Term;
    /// A pass's sum.
    type Sum;

    /// The term for `scalar * point`.
    fn term(point: &Self::Point, scalar: &Self::Scalar) -> Self::Term;

    /// The term of scalar one that carries `sum` into the next pass, if any.
    fn carry(sum: &Self::Sum) -> Option<Self::Term>;

    /// The sum of each term's scalar times its point.
    fn pass(terms: &[Self::Term]) -> Self::Sum;
}

pub(crate) fn sum_passes<'a, S: SumPass>(
    terms: impl Iterator<Item = (&'a S::Point, &'a S::Scalar)>,
) -> S::Sum
where
    S::Point: 'a,
    S::Scalar: 'a,
{
    let mut terms = terms
        .map(|(point, scalar)| S::term(point, scalar))
        .peekable();
    let size = terms.size_hint().0.min(SUM_PASS);
    let mut pass = Vec::with_capacity(size.saturating_add(1));
    let mut sum = None;
    loop {
        pass.clear();
        pass.extend(sum.as_ref().and_then(S::carry));
        pass.extend(terms.by_ref().take(SUM_PASS));
        let total = S::pass(&pass);
        if terms.peek().is_none() {
            return total;
        }
        sum = Some(total);
    }
}

```
-/

namespace rind.publicSum

/-- A group's translated `SumPass` instance, with its caller's iterator's
`next`. -/
structure Ops (I P Sc T S : Type _) where
  next : I → Result (Option (P × Sc) × I)
  term : P → Sc → Result T
  carry : S → Result (Option T)
  pass : Slice T → Result S

/-- `Peekable<Map<I, _>>`: the term `peek` drew and kept, if any, and the
caller's iterator. -/
structure Terms (I T : Type _) where
  peeked : Option (Option T)
  iter : I

section
variable {I P Sc T S : Type _}

/-- `Map::next`: the term for the iterator's next point and scalar. -/
def Ops.mapNext (op : Ops I P Sc T S) (it : I) : Result (Option T × I) := do
  let (o, it) ← op.next it
  match o with
  | none => ok (none, it)
  | some (p, s) => do
    let t ← op.term p s
    ok (some t, it)

/-- `Peekable::next`: the kept term, or else the next one. -/
def Ops.termsNext (op : Ops I P Sc T S) (ts : Terms I T) : Result (Option T × Terms I T) :=
  match ts.peeked with
  | some o => ok (o, { ts with peeked := none })
  | none => do
    let (o, it) ← op.mapNext ts.iter
    ok (o, { peeked := none, iter := it })

/-- `Peekable::peek`: the kept term, or else the next one, which it keeps. -/
def Ops.peek (op : Ops I P Sc T S) (ts : Terms I T) : Result (Option T × Terms I T) :=
  match ts.peeked with
  | some o => ok (o, ts)
  | none => do
    let (o, it) ← op.mapNext ts.iter
    ok (o, { peeked := some o, iter := it })

/-- `pass.extend(terms.by_ref().take(n))`'s terms: `Take` draws at most `n`,
and `extend` stops at the first `None`. -/
def Ops.take (op : Ops I P Sc T S) : Nat → Terms I T → Result (List T × Terms I T)
  | 0, ts => ok ([], ts)
  | n + 1, ts => do
    let (o, ts) ← op.termsNext ts
    match o with
    | none => ok ([], ts)
    | some t => do
      let (rest, ts) ← op.take n ts
      ok (t :: rest, ts)

/-- `SUM_PASS`. -/
def sumPass : Nat := 128

/-- The loop from `sum`, the last pass's sum if any: each pass sums its carry
and at most `SUM_PASS` more terms, until `peek` finds none left. -/
def Ops.passes (op : Ops I P Sc T S) (ts : Terms I T) (sum : Option S) : Result S := do
  let carry ← match sum with
    | none => ok none
    | some s => op.carry s
  let (items, ts) ← op.take sumPass ts
  let terms := carry.toList ++ items
  if h : terms.length ≤ Usize.max then do
    let total ← op.pass (Slice.from terms h)
    let (o, ts) ← op.peek ts
    match o with
    | none => ok total
    | some _ => op.passes ts (some total)
  else fail .panic
partial_fixpoint

/-- `sum_passes`. -/
def Ops.sumPasses (op : Ops I P Sc T S) (it : I) : Result S :=
  op.passes { peeked := none, iter := it } none

/-- `next` yields `xs` from `it` in order, then `None`, leaving the iterator as
it was. -/
inductive Yields {X : Type _} (next : I → Result (Option X × I)) : I → List X → Prop
  | nil {it : I} : next it = ok (none, it) → Yields next it []
  | cons {it it' : I} {x : X} {xs : List X} :
      next it = ok (some x, it') → Yields next it' xs → Yields next it (x :: xs)

/-! ## Correctness

Given what each item, term, and sum stands for in a monoid, a
sum of the passes stands for the sum of what the items do, when `term` maps
an item to a term standing for the same, `carry` gives terms summing to what
its sum stands for, and `pass` sums its terms. -/

variable {G : Type _}

/-- What the terms left stand for: the kept one's, if `peek` drew one, then
those of the items the iterator has left. -/
def Ops.Left (op : Ops I P Sc T S) (ItemRep : P × Sc → G → Prop) (TermRep : T → G → Prop)
    (ts : Terms I T) (gs : List G) : Prop :=
  match ts.peeked with
  | none => ∃ xs, Yields op.next ts.iter xs ∧ List.Forall₂ ItemRep xs gs
  | some none => False
  | some (some t) => ∃ g gs', gs = g :: gs' ∧ TermRep t g ∧
      ∃ xs, Yields op.next ts.iter xs ∧ List.Forall₂ ItemRep xs gs'

variable (op : Ops I P Sc T S) (ItemRep : P × Sc → G → Prop) (TermRep : T → G → Prop)
  (SumRep : S → G → Prop)

theorem Ops.mapNext_spec (hterm : ∀ p s g, ItemRep (p, s) g → op.term p s ⦃ t => TermRep t g ⦄)
    (it : I) (xs : List (P × Sc)) (gs : List G) (hy : Yields op.next it xs)
    (hxs : List.Forall₂ ItemRep xs gs) :
    op.mapNext it ⦃ (o, it') =>
      match o with
      | none => gs = [] ∧ ∃ xs, Yields op.next it' xs ∧ List.Forall₂ ItemRep xs []
      | some t => ∃ g gs', gs = g :: gs' ∧ TermRep t g ∧
          ∃ xs, Yields op.next it' xs ∧ List.Forall₂ ItemRep xs gs' ⦄ := by
  unfold Ops.mapNext
  cases hy with
  | nil h =>
    cases hxs
    rw [h]
    simp only [bind_ok, uncurry_apply_pair, WP.spec_ok]
    exact ⟨trivial, [], Yields.nil h, List.Forall₂.nil⟩
  | cons h hy' =>
    rename_i it' x xs'
    obtain ⟨p, s⟩ := x
    cases hxs with
    | cons hx hxs' =>
      rename_i g gs'
      rw [h]
      simp only [bind_ok, uncurry_apply_pair]
      apply WP.spec_bind (hterm p s g hx)
      intro t ht
      simp only [WP.spec_ok, uncurry_apply_pair]
      exact ⟨g, gs', rfl, ht, xs', hy', hxs'⟩

theorem Ops.termsNext_spec (hterm : ∀ p s g, ItemRep (p, s) g → op.term p s ⦃ t => TermRep t g ⦄)
    (ts : Terms I T) (gs : List G) (hl : op.Left ItemRep TermRep ts gs) :
    op.termsNext ts ⦃ (o, ts') =>
      match o with
      | none => gs = [] ∧ op.Left ItemRep TermRep ts' []
      | some t => ∃ g gs', gs = g :: gs' ∧ TermRep t g ∧ op.Left ItemRep TermRep ts' gs' ⦄ := by
  rcases ts with ⟨peeked, it⟩
  unfold Ops.termsNext
  unfold Ops.Left at hl
  cases peeked with
  | none =>
    obtain ⟨xs, hy, hxs⟩ := hl
    apply WP.spec_bind (op.mapNext_spec ItemRep TermRep hterm it xs gs hy hxs)
    rintro ⟨o, it'⟩ h
    simp only [uncurry_apply_pair, WP.spec_ok] at h ⊢
    cases o with
    | none => exact ⟨h.1, h.2⟩
    | some t => exact h
  | some o =>
    cases o with
    | none => exact hl.elim
    | some t =>
      obtain ⟨g, gs', rfl, ht, xs, hy, hxs⟩ := hl
      simp only [WP.spec_ok, uncurry_apply_pair]
      exact ⟨g, gs', rfl, ht, xs, hy, hxs⟩

theorem Ops.take_spec (hterm : ∀ p s g, ItemRep (p, s) g → op.term p s ⦃ t => TermRep t g ⦄)
    (n : Nat) (ts : Terms I T) (gs : List G) (hl : op.Left ItemRep TermRep ts gs) :
    op.take n ts ⦃ (items, ts') => ∃ gs₁ gs₂, gs = gs₁ ++ gs₂ ∧ List.Forall₂ TermRep items gs₁ ∧
      gs₁.length = min n gs.length ∧ op.Left ItemRep TermRep ts' gs₂ ⦄ := by
  induction n generalizing ts gs with
  | zero =>
    unfold Ops.take
    simp only [WP.spec_ok, uncurry_apply_pair]
    exact ⟨[], gs, rfl, List.Forall₂.nil, by simp, hl⟩
  | succ n ih =>
    unfold Ops.take
    apply WP.spec_bind (op.termsNext_spec ItemRep TermRep hterm ts gs hl)
    rintro ⟨o, ts'⟩ h
    simp only [uncurry_apply_pair] at h ⊢
    cases o with
    | none =>
      obtain ⟨rfl, hl'⟩ := h
      simp only [WP.spec_ok, uncurry_apply_pair]
      exact ⟨[], [], rfl, List.Forall₂.nil, by simp, hl'⟩
    | some t =>
      obtain ⟨g, gs', rfl, ht, hl'⟩ := h
      apply WP.spec_bind (ih ts' gs' hl')
      rintro ⟨rest, ts''⟩ h
      simp only [uncurry_apply_pair] at h
      obtain ⟨gs₁, gs₂, rfl, hr, hlen, hl''⟩ := h
      simp only [WP.spec_ok, uncurry_apply_pair]
      refine ⟨g :: gs₁, gs₂, rfl, List.Forall₂.cons ht hr, ?_, hl''⟩
      simp only [List.length_cons, List.length_append] at hlen ⊢
      omega

theorem Ops.peek_spec (hterm : ∀ p s g, ItemRep (p, s) g → op.term p s ⦃ t => TermRep t g ⦄)
    (ts : Terms I T) (gs : List G) (hl : op.Left ItemRep TermRep ts gs) :
    op.peek ts ⦃ (o, ts') =>
      match o with
      | none => gs = []
      | some _ => gs ≠ [] ∧ op.Left ItemRep TermRep ts' gs ⦄ := by
  rcases ts with ⟨peeked, it⟩
  unfold Ops.peek
  unfold Ops.Left at hl
  cases peeked with
  | none =>
    obtain ⟨xs, hy, hxs⟩ := hl
    apply WP.spec_bind (op.mapNext_spec ItemRep TermRep hterm it xs gs hy hxs)
    rintro ⟨o, it'⟩ h
    simp only [uncurry_apply_pair, WP.spec_ok] at h ⊢
    cases o with
    | none => exact h.1
    | some t =>
      obtain ⟨g, gs', rfl, ht, h'⟩ := h
      exact ⟨List.cons_ne_nil _ _, g, gs', rfl, ht, h'⟩
  | some o =>
    cases o with
    | none => exact hl.elim
    | some t =>
      obtain ⟨g, gs', rfl, ht, h'⟩ := hl
      simp only [WP.spec_ok, uncurry_apply_pair]
      exact ⟨List.cons_ne_nil _ _, g, gs', rfl, ht, h'⟩

variable [AddMonoid G]

/-- What the last pass's sum stands for: nothing before the first pass. -/
def SumOk (sum : Option S) (acc : G) : Prop :=
  match sum with
  | none => acc = 0
  | some s => SumRep s acc

theorem Ops.passes_spec (hterm : ∀ p s g, ItemRep (p, s) g → op.term p s ⦃ t => TermRep t g ⦄)
    (hcarry : ∀ s g, SumRep s g → op.carry s ⦃ c => ∃ gs, List.Forall₂ TermRep c.toList gs ∧ gs.sum = g ⦄)
    (hpass : ∀ (ts : Slice T) (gs : List G), ts.val.length ≤ sumPass + 1 →
      List.Forall₂ TermRep ts.val gs → op.pass ts ⦃ r => SumRep r gs.sum ⦄)
    (n : Nat) (ts : Terms I T) (sum : Option S) (acc : G) (gs : List G) (hn : gs.length = n)
    (hl : op.Left ItemRep TermRep ts gs) (hs : SumOk SumRep sum acc) :
    op.passes ts sum ⦃ r => SumRep r (acc + gs.sum) ⦄ := by
  induction n using Nat.strong_induction_on generalizing ts sum acc gs with
  | _ n ih =>
  rw [Ops.passes.eq_def]
  have hc : (match sum with | none => ok none | some s => op.carry s) ⦃ c =>
      ∃ cs, List.Forall₂ TermRep c.toList cs ∧ cs.sum = acc ⦄ := by
    cases sum with
    | none =>
      simp only [WP.spec_ok]
      exact ⟨[], List.Forall₂.nil, hs.symm⟩
    | some s => exact hcarry s acc hs
  apply WP.spec_bind hc
  rintro c ⟨cs, hcs, hcsum⟩
  apply WP.spec_bind (op.take_spec ItemRep TermRep hterm sumPass ts gs hl)
  rintro ⟨items, ts'⟩ h
  simp only [uncurry_apply_pair] at h ⊢
  obtain ⟨gs₁, gs₂, rfl, hitems, hlen, hl'⟩ := h
  have hlen' : (c.toList ++ items).length ≤ sumPass + 1 := by
    have h1 := hitems.length_eq
    have h2 : c.toList.length ≤ 1 := by
      cases c <;> simp only [Option.toList, List.length_nil, List.length_cons] <;> omega
    simp only [List.length_append]
    omega
  have hmax : (c.toList ++ items).length ≤ Usize.max := by
    have : sumPass + 1 ≤ Usize.max := by
      rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [sumPass, U32.max_eq, U64.max_eq]
    omega
  split
  case isFalse h => exact absurd hmax h
  case isTrue =>
    apply WP.spec_bind (hpass (Slice.from (c.toList ++ items) hmax) (cs ++ gs₁) (by simpa using hlen')
      (by simpa using List.rel_append hcs hitems))
    intro total htotal
    apply WP.spec_bind (op.peek_spec ItemRep TermRep hterm ts' gs₂ hl')
    rintro ⟨o, ts''⟩ h
    simp only [uncurry_apply_pair] at h ⊢
    cases o with
    | none =>
      subst h
      simp only [WP.spec_ok]
      simpa [List.sum_append, hcsum] using htotal
    | some _ =>
      obtain ⟨hne, hl''⟩ := h
      have hlt : gs₂.length < n := by
        have hpos : gs₁.length ≠ 0 := by
          rw [hlen]
          cases gs₂ with
          | nil => exact absurd rfl hne
          | cons _ _ => simp [sumPass]
        simp only [List.length_append] at hn
        omega
      have := ih gs₂.length hlt ts'' (some total) (acc + gs₁.sum) gs₂ rfl hl''
        (by simpa [SumOk, List.sum_append, hcsum] using htotal)
      simpa [List.sum_append, add_assoc] using this

/-- `sum_passes` over the items `it` yields sums what they stand for. -/
theorem Ops.sumPasses_spec (hterm : ∀ p s g, ItemRep (p, s) g → op.term p s ⦃ t => TermRep t g ⦄)
    (hcarry : ∀ s g, SumRep s g → op.carry s ⦃ c => ∃ gs, List.Forall₂ TermRep c.toList gs ∧ gs.sum = g ⦄)
    (hpass : ∀ (ts : Slice T) (gs : List G), ts.val.length ≤ sumPass + 1 →
      List.Forall₂ TermRep ts.val gs → op.pass ts ⦃ r => SumRep r gs.sum ⦄)
    (it : I) (xs : List (P × Sc)) (gs : List G) (hy : Yields op.next it xs)
    (hxs : List.Forall₂ ItemRep xs gs) :
    op.sumPasses it ⦃ r => SumRep r gs.sum ⦄ := by
  have := op.passes_spec ItemRep TermRep SumRep hterm hcarry hpass gs.length
    { peeked := none, iter := it } none 0 gs rfl ⟨xs, hy, hxs⟩ (by simp [SumOk])
  simpa [Ops.sumPasses] using this


/-! ## Items standing for products

Each group's items stand for a point times its scalar, for some point the
item holds. -/

theorem forall₂_of_zipWith {α β γ : Type _} [Inhabited α] [Inhabited β] (R : α → β → Prop)
    (f : α → β → γ) (Xs : List α) (ts : List β) (hl : Xs.length = ts.length)
    (hR : ∀ n < ts.length, R Xs[n]! ts[n]!) :
    List.Forall₂ (fun t g => ∃ X, R X t ∧ g = f X t) ts (List.zipWith f Xs ts) := by
  induction ts generalizing Xs with
  | nil =>
    cases Xs with
    | nil => exact List.Forall₂.nil
    | cons _ _ => simp at hl
  | cons t ts ih =>
    cases Xs with
    | nil => simp at hl
    | cons X Xs =>
      simp only [List.zipWith_cons_cons]
      refine List.Forall₂.cons ⟨X, by simpa using hR 0 (by simp), rfl⟩ (ih Xs (by simpa using hl) ?_)
      intro n hn
      simpa using hR (n + 1) (by simp; omega)

theorem zipWith_of_forall₂ {α β γ : Type _} [Inhabited α] [Inhabited β] (R : α → β → Prop)
    (f : α → β → γ) (ts : List β) (gs : List γ)
    (h : List.Forall₂ (fun t g => ∃ X, R X t ∧ g = f X t) ts gs) :
    ∃ Xs : List α, Xs.length = ts.length ∧ (∀ n < ts.length, R Xs[n]! ts[n]!) ∧
      gs = List.zipWith f Xs ts := by
  induction h with
  | nil => exact ⟨[], rfl, by simp, rfl⟩
  | cons hx _ ih =>
    rename_i t g ts gs
    obtain ⟨X, hX, rfl⟩ := hx
    obtain ⟨Xs, hl, hR, rfl⟩ := ih
    refine ⟨X :: Xs, by simp [hl], ?_, rfl⟩
    intro n hn
    cases n with
    | zero => simpa using hX
    | succ n => simpa using hR n (by simpa using hn)

end

end rind.publicSum
