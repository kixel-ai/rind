module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result

/-- `core::array::IntoIter<T, N>`: the elements not yet yielded, in order. -/
structure core.array.iter.IntoIter (T : Type _) (N : Std.Usize) where
  rest : List T

/-- `<[T; N] as IntoIterator>::into_iter`: every element, in order. -/
def Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter {T : Type _} {N : Std.Usize}
    (a : Array T N) : Result (core.array.iter.IntoIter T N) :=
  Std.Result.ok ⟨a.val⟩

/-- `array::IntoIter::next`: the first element not yet yielded, and `None`
from then on once there is none. -/
def core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next {T : Type _} {N : Std.Usize}
    (it : core.array.iter.IntoIter T N) : Result (Option T × core.array.iter.IntoIter T N) :=
  match it.rest with
  | [] => Std.Result.ok (none, it)
  | x :: xs => Std.Result.ok (some x, ⟨xs⟩)

/-- `Chain` stops polling its first iterator once it yields `None`. -/
structure core.iter.adapters.chain.Chain (A B : Type _) where
  first : Option A
  second : B

/-- `Iterator::chain` converts the second input immediately. -/
def core.iter.traits.iterator.Iterator.chain.default {A U T B : Type _}
    (_ : core.iter.traits.iterator.Iterator A T) (inst : core.iter.traits.collect.IntoIterator U T B)
    (a : A) (u : U) : Result (core.iter.adapters.chain.Chain A B) := do
  let b ← inst.into_iter u
  ok ⟨some a, b⟩

/-- `Chain::next` switches to the second iterator on the same call. -/
def core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next {A B T : Type _}
    (left : core.iter.traits.iterator.Iterator A T) (right : core.iter.traits.iterator.Iterator B T)
    (it : core.iter.adapters.chain.Chain A B) : Result (Option T × core.iter.adapters.chain.Chain A B) := do
  let first ← match it.first with
    | some a => do
      let (t, a') ← left.next a
      ok (t.map (·, a'))
    | none => ok none
  match first with
  | some (t, a') => ok (some t, ⟨some a', it.second⟩)
  | none =>
    let (t, b') ← right.next it.second
    ok (t, ⟨none, b'⟩)

/-- `Iterator::find_map`: `f` on each item in order until it gives `Some`,
which it returns, or `None` once the items run out. -/
def core.iter.traits.iterator.Iterator.find_map.default {Self B F Item : Type _}
    (inst : core.iter.traits.iterator.Iterator Self Item)
    (fnInst : core.ops.function.FnMut F Item (Option B)) (self : Self) (f : F) :
    Result (Option B × Self) := do
  let (o, self) ← inst.next self
  match o with
  | none => Std.Result.ok (none, self)
  | some x =>
    let (r, f) ← fnInst.call_mut f x
    match r with
    | some b => Std.Result.ok (some b, self)
    | none => core.iter.traits.iterator.Iterator.find_map.default inst fnInst self f
partial_fixpoint
