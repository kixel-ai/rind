module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result

/-! Models of primitives, slices, arrays, Option and Result shared by the
translations. Numeric operations, iterators, allocation, formatting and
randomness have their own modules under `Rind.Core`. -/

/-- `Result::ok`. -/
def core.result.Result.ok {T E : Type _} :
    core.result.Result T E → Result (Option T)
  | .Ok x => Std.Result.ok (some x)
  | .Err _ => Std.Result.ok none

/-- `Result::map`. -/
def core.result.Result.map {T E U F : Type _} (inst : core.ops.function.FnOnce F T U) :
    core.result.Result T E → F → Result (core.result.Result U E)
  | .Ok x, f => do
    let y ← inst.call_once f x
    Std.Result.ok (.Ok y)
  | .Err e, _ => Std.Result.ok (.Err e)

/-- `<[T]>::first`. -/
def core.slice.Slice.first {T : Type _} (s : Slice T) : Result (Option T) :=
  Std.Result.ok s.val.head?

/-- `Option<&T>::copied`, of a value Aeneas passes by copy already. -/
def core.option.OptionShared0T.copied {T : Type _} (_ : core.marker.Copy T) (o : Option T) :
    Result (Option T) :=
  Std.Result.ok o

/-- `<[T]>::split_first`. -/
def core.slice.Slice.split_first {T : Type _} (s : Slice T) : Result (Option (T × Slice T)) :=
  match h : s.val with
  | [] => Std.Result.ok none
  | x :: rest => Std.Result.ok (some (x, .from rest (by have := s.property; simp [h] at this; omega)))

/-- `Option::as_deref_mut`: the contents' `deref_mut` borrow. Its write-back
keeps the variant, which the borrow cannot change. -/
def core.option.Option.as_deref_mut {T Target : Type _} (inst : core.ops.deref.DerefMut T Target) :
    Option T → Result (Option Target × (Option Target → Option T))
  | none => Std.Result.ok (none, fun _ => none)
  | some x => do
    let (y, back) ← inst.deref_mut x
    Std.Result.ok (some y, fun o => some (match o with | some y' => back y' | none => x))

/-- `<&mut [T]>::default`: the empty slice. -/
def Mut0Slice.Insts.CoreDefaultDefault.default (T : Type _) : Result (Slice T) :=
  Std.Result.ok (Slice.new T)

/-- `Option::unwrap_or_default` of a mutable borrow returns the contents,
or the default, whose write-back leaves `None`. -/
def core.option.Option.unwrap_or_default {T : Type _} (inst : core.default.Default T) :
    Option T → Result (T × (T → Option T))
  | some x => Std.Result.ok (x, fun y => some y)
  | none => do
    let d ← inst.default
    Std.Result.ok (d, fun _ => none)

/-- `Option`'s `?`: continue with the value, or break with `None`. -/
def core.option.Option.Insts.CoreOpsTry_traitTry.branch {T : Type _} :
    Option T → Result (core.ops.control_flow.ControlFlow (Option Never) T)
  | some x => ok (.Continue x)
  | none => ok (.Break none)

/-- `Option`'s `?` returning a `None` residual. -/
def core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
    (T : Type _) (_ : Option Never) : Result (Option T) :=
  ok none

/-- `<[T]>::first_chunk::<N>`: the first `N` elements, if there are that many. -/
def core.slice.Slice.first_chunk {T : Type _} (N : Std.Usize) (s : Slice T) :
    Result (Option (Array T N)) :=
  if h : N.val ≤ s.length then
    Std.Result.ok (some (Array.from (s.val.take N.val) (by simp [Slice.length] at h; simp [h])))
  else Std.Result.ok none

/-- `<[T]>::first_chunk_mut::<N>`: the first `N` elements and a write-back. -/
def core.slice.Slice.first_chunk_mut {T : Type _} (N : Std.Usize) (s : Slice T) :
    Result ((Option (Array T N)) × (Option (Array T N) → Slice T)) :=
  if h : N.val ≤ s.length then
    Std.Result.ok (some (Array.from (s.val.take N.val) (by simp [Slice.length] at h; simp [h])), fun o =>
      match o with
      | none => s
      | some a => Slice.from (s.val.setSlice! 0 a.val) (by
          simp only [List.length_setSlice!]
          exact s.property))
  else Std.Result.ok (none, fun _ => s)

/-- `<[[T; N]]>::as_flattened_mut`: the arrays' elements in order, which write
back to them `N` at a time. Rust's length never overflows for an element with
a size, so the failure is unreachable. -/
def core.slice.SliceArray.as_flattened_mut {T : Type _} {N : Std.Usize} (s : Slice (Array T N)) :
    Result ((Slice T) × (Slice T → Slice (Array T N))) :=
  let flat := s.val.flatMap (·.val)
  if h : flat.length ≤ Usize.max then
    Std.Result.ok (Slice.from flat h, fun t =>
      Slice.from (s.val.mapIdx fun i a =>
        a.from_slice (Slice.from ((t.val.drop (i * N.val)).take N.val)
          (by have := t.property; simp only [List.length_take, List.length_drop]; omega)))
        (by simp))
  else Std.Result.fail .panic

/-- `<[[T; N]]>::as_flattened`: the arrays' elements in order. Rust's length
never overflows for an element with a size, so the failure is unreachable. -/
def core.slice.SliceArray.as_flattened {T : Type _} {N : Std.Usize} (s : Slice (Array T N)) :
    Result (Slice T) :=
  let flat := s.val.flatMap (·.val)
  if h : flat.length ≤ Usize.max then Std.Result.ok (Slice.from flat h)
  else Std.Result.fail .panic

/-- `<Option<T> as Clone>::clone`: the value's own clone, if there is one. -/
def core.option.Option.Insts.CoreCloneClone.clone {T : Type _} (inst : core.clone.Clone T) :
    Option T → Result (Option T)
  | none => Std.Result.ok none
  | some x => do
    let y ← inst.clone x
    Std.Result.ok (some y)

/-- `<[T; N]>::map`: `f` called on each element in order. -/
def core.array.Array.map {T F U : Type _} {N : Std.Usize} (inst : core.ops.function.FnMut F T U)
    (a : Array T N) (f : F) : Result (Array U N) := do
  let (l, _) ← a.val.foldlM (fun (acc, f) x => do
    let (y, f) ← inst.call_mut f x
    ok (acc ++ [y], f)) ([], f)
  if h : l.length = N.val then ok (Array.from l h) else fail .panic

/-- `bool::then_some`. -/
def core.bool.Bool.then_some {T : Type _} (b : Bool) (t : T) : Result (Option T) :=
  Std.Result.ok (if b then some t else none)

/-- `<&[T] as PartialEq<[U; N]>>::eq`: the slice compared with the whole
array, as slices. -/
def Shared0Slice.Insts.CoreCmpPartialEqArray.eq {T U : Type _} {N : Std.Usize}
    (inst : core.cmp.PartialEq T U) (s : Slice T) (a : Array U N) : Result Bool :=
  core.slice.cmp.PartialEqSlice.eq inst s a.to_slice

/-- `<[T]>::as_chunks::<N>`: the slice's leading `N`-element chunks, and what
is left. It panics for `N` of zero. -/
def core.slice.Slice.as_chunks {T : Type _} (N : Std.Usize) (s : Slice T) :
    Result ((Slice (Array T N)) × (Slice T)) :=
  if N.val = 0 then Std.Result.fail .panic
  else
    let k := s.length / N.val
    have hk : k * N.val ≤ s.length := Nat.div_mul_le_self _ _
    Std.Result.ok
      (Slice.from (List.ofFn fun i : Fin k =>
          Array.from ((s.val.drop (i.val * N.val)).take N.val) (by
            have : (i.val + 1) * N.val ≤ k * N.val := Nat.mul_le_mul_right _ i.isLt
            simp only [List.length_take, List.length_drop, Slice.length] at hk ⊢
            rw [Nat.add_mul, Nat.one_mul] at this
            omega))
        (by have := s.property; simp only [List.length_ofFn]
            exact le_trans (Nat.div_le_self _ _) this),
       Slice.from (s.val.drop (k * N.val)) (by have := s.property; simp; omega))

/-- `<[T]>::as_chunks_mut::<N>`: `as_chunks`'s views, which write back to the
slice the chunks in order, then what is left. -/
def core.slice.Slice.as_chunks_mut {T : Type _} (N : Std.Usize) (s : Slice T) :
    Result (((Slice (Array T N)) × (Slice T)) × ((Slice (Array T N)) × (Slice T) → Slice T)) := do
  let views ← core.slice.Slice.as_chunks N s
  ok (views, fun (chunks, rest) =>
    let l := chunks.val.flatMap (·.val) ++ rest.val
    if h : l.length ≤ Usize.max then Slice.from l h else s)

/-- `<[T]>::split_first_chunk::<N>`: the first `N` elements and the rest, if
there are that many. -/
def core.slice.Slice.split_first_chunk {T : Type _} (N : Std.Usize) (s : Slice T) :
    Result (Option ((Array T N) × (Slice T))) :=
  if h : N.val ≤ s.length then
    Std.Result.ok (some (Array.from (s.val.take N.val) (by simp [Slice.length] at h; simp [h]),
      Slice.from (s.val.drop N.val) (by have := s.property; simp; omega)))
  else Std.Result.ok none

/-- `core::slice::from_mut`: the one-element slice, which writes back to it. -/
def core.slice.raw.from_mut {T : Type _} (x : T) : Result ((Slice T) × (Slice T → T)) :=
  Std.Result.ok (Slice.from [x] (by simp; scalar_tac), fun s => s.val.headD x)

/-- `<[T]>::last_chunk::<N>`: the last `N` elements, if there are that many. -/
def core.slice.Slice.last_chunk {T : Type _} (N : Std.Usize) (s : Slice T) :
    Result (Option (Array T N)) :=
  if h : N.val ≤ s.length then
    Std.Result.ok (some (Array.from (s.val.drop (s.length - N.val)) (by
      simp [Slice.length] at h ⊢; omega)))
  else Std.Result.ok none

/-- Write-only storage starts with arbitrary contents. The caller must prove
every word is written before reading the result. -/
abbrev core.mem.maybe_uninit.MaybeUninit (T : Type _) : Type _ := T

/-- `ManuallyDrop<T>`, which only keeps `T`'s drop from running: the value it
wraps. -/
abbrev core.mem.manually_drop.ManuallyDrop (T : Type _) : Type _ := T

/-- `<ManuallyDrop<T> as DerefMut>::deref_mut`: the wrapped value, which the
borrow writes back whole. -/
def core.mem.manually_drop.ManuallyDrop.Insts.CoreOpsDerefDerefMut.deref_mut {T : Type _} (x : T) :
    Result (T × (T → T)) :=
  Std.Result.ok (x, fun y => y)

/-- `ManuallyDrop::new`, which Aeneas translates as the value it wraps. -/
def core.mem.manually_drop.ManuallyDrop.new {T : Type _} (x : T) : Result T :=
  Std.Result.ok x

/-- `<ManuallyDrop<T> as Deref>::deref`: the wrapped value. -/
def core.mem.manually_drop.ManuallyDrop.Insts.CoreOpsDerefDeref.deref {T : Type _} (x : T) :
    Result T :=
  Std.Result.ok x

/-- `<[T]>::last`. -/
def core.slice.Slice.last {T : Type _} (s : Slice T) : Result (Option T) :=
  Std.Result.ok s.val.getLast?

/-- `RangeInclusive::contains`, through `RangeBounds::contains`: the start
at most the item, and the item at most the end, or below it once the range
is exhausted. -/
def core.ops.range.RangeInclusive.contains {Idx U : Type _}
    (_ : core.cmp.PartialOrd Idx Idx) (startInst : core.cmp.PartialOrd Idx U)
    (endInst : core.cmp.PartialOrd U Idx) (r : core.ops.range.RangeInclusive Idx) (item : U) :
    Result Bool := do
  let above ← startInst.le r.start item
  if above then
    if r.exhausted then endInst.lt item r.«end» else endInst.le item r.«end»
  else Std.Result.ok false

/-- `Option`'s `PartialEq`: both `None`, or both `Some` of equal values. -/
def core.option.Option.Insts.CoreCmpPartialEqOption.eq {T : Type _}
    (inst : core.cmp.PartialEq T T) : Option T → Option T → Result Bool
  | none, none => Std.Result.ok true
  | some a, some b => inst.eq a b
  | _, _ => Std.Result.ok false

/-- `<&mut A as PartialEq<&mut B>>::eq`: `A`'s `PartialEq<B>`. -/
def Mut1A.Insts.CoreCmpPartialEqMut0B.eq {A B : Type _} (inst : core.cmp.PartialEq A B)
    (a : A) (b : B) : Result Bool :=
  inst.eq a b

/-- `core::array::from_fn`: `f` called on each index in order. -/
def core.array.from_fn {T F : Type _} (N : Std.Usize)
    (inst : core.ops.function.FnMut F Std.Usize T) (f : F) : Result (Array T N) := do
  let (l, _) ← (List.range N.val).attach.foldlM (fun (acc, f) ⟨i, hi⟩ => do
    let (y, f) ← inst.call_mut f (UScalar.ofNatCore i (Nat.lt_trans (List.mem_range.mp hi) N.hBounds))
    ok (acc ++ [y], f)) ([], f)
  if h : l.length = N.val then ok (Array.from l h) else fail .panic

/-- `<Option<T> as Default>::default`: `None`. -/
def core.option.Option.Insts.CoreDefaultDefault.default (T : Type _) : Result (Option T) :=
  ok none

/-- `<&T as AsRef<U>>::as_ref`: `T`'s, since Aeneas erases the reference. -/
def Shared0T.Insts.CoreConvertAsRef.as_ref {T U : Type _} (inst : core.convert.AsRef T U) (x : T) :
    Result U :=
  inst.as_ref x

/-- `<[T] as AsRef<[T]>>::as_ref`: the slice itself. -/
def Slice.Insts.CoreConvertAsRefSlice.as_ref {T : Type _} (s : Slice T) : Result (Slice T) :=
  ok s

/-- A loop whose every turn keeps `inv` meets `post` if it returns: no
termination argument. -/
theorem loop_dspec {α β : Type} (inv : α → Prop) (post : β → Prop)
    (body : α → Result (ControlFlow α β))
    (hBody : ∀ x, inv x → body x ⦃ r => match r with
      | .done y => post y
      | .cont x' => inv x' ⦄div) :
    ∀ x, inv x → loop body x ⦃ post ⦄div := by
  suffices h : ∀ x : {x // inv x}, loop body x.1 ⦃ post ⦄div from fun x hx => h ⟨x, hx⟩
  dspec_induction loop
  intro loop' ih x
  apply WP.dspec_bind (hBody x.1 x.2)
  intro r hr
  cases r with
  | cont x' => exact ih ⟨x', hr⟩
  | done y => simpa using hr

/-- `range_loop'` without termination: if the loop returns, it meets `post`. -/
theorem range_loop_dspec {σ τ : Type} (n : ℕ) (inv : ℕ → σ → Prop) (post : τ → Prop)
    (body : core.ops.range.Range Usize × σ → Result (ControlFlow (core.ops.range.Range Usize × σ) τ))
    (hbody : ∀ (it : core.ops.range.Range Usize) (s : σ), it.end.val = n → it.start.val ≤ n →
      inv it.start.val s →
      body (it, s) ⦃ r => match r with
        | .done y => post y
        | .cont x => x.1.end.val = n ∧ x.1.start.val = it.start.val + 1 ∧ it.start.val < n ∧
            inv x.1.start.val x.2 ⦄div)
    (it : core.ops.range.Range Usize) (s : σ) (he : it.end.val = n) (hs : it.start.val ≤ n)
    (hinv : inv it.start.val s) :
    loop body (it, s) ⦃ post ⦄div := by
  refine loop_dspec (fun x => x.1.end.val = n ∧ x.1.start.val ≤ n ∧ inv x.1.start.val x.2) post body ?_
    (it, s) ⟨he, hs, hinv⟩
  rintro ⟨it, s⟩ ⟨he, hs, hinv⟩
  apply WP.dspec_mono (hbody it s he hs hinv)
  rintro (x | y) h
  · obtain ⟨h1, h2, h3, h4⟩ := h
    exact ⟨h1, by omega, h4⟩
  · exact h

/-- If `e` never fails and every return establishes `H`, then `¬ H` forces `e`
to diverge without failing or panicking. -/
theorem dspec_false_of_not {α : Type} {e : Result α} {H : Prop}
    (hdiv : e ⦃ fun _ => H ⦄div) (hn : ¬ H) : e ⦃ _ => False ⦄div :=
  WP.dspec_mono hdiv (fun _ h => hn h)

/-- If `e` returns a value meeting `P` whenever `H` holds, and never fails while
establishing `H` on return, then every return satisfies `H ∧ P`. -/
theorem dspec_of_spec_and_halts {α : Type} {e : Result α} {H : Prop} {P : α → Prop}
    (hspec : H → e ⦃ P ⦄) (hdiv : e ⦃ fun _ => H ⦄div) :
    e ⦃ fun r => H ∧ P r ⦄div := by
  by_cases hH : H
  · exact WP.dspec_mono (WP.spec_dspec _ _ _ (hspec hH)) (fun _ hr => ⟨hH, hr⟩)
  · exact WP.dspec_mono hdiv (fun _ h => absurd h hH)
