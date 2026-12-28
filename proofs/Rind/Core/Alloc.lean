module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result

/-- The boxed byte slice owns the same bytes. Only instantiated at u8. -/
def BoxSlice.Insts.CoreConvertFromShared0Slice.from {T : Type} (_ : core.clone.Clone T)
    (xs : Slice T) : Result (Slice T) := ok xs

/-- `<Vec<T> as AsMut<[T]>>::as_mut`: the whole vector, which writes back to it. -/
def alloc.vec.Vec.Insts.CoreConvertAsMutSlice.as_mut {T : Type _} (_A : Type _) (v : alloc.vec.Vec T) :
    Result ((Slice T) × (Slice T → alloc.vec.Vec T)) :=
  ok (alloc.vec.Vec.deref_mut v)

/-- `impl AsMut<[T]> for Vec<T>`, as Aeneas translates it. -/
@[reducible]
def alloc.vec.Vec.Insts.CoreConvertAsMutSlice (T : Type _) (A : Type _) :
    core.convert.AsMut (alloc.vec.Vec T) (Slice T) := {
  as_mut := alloc.vec.Vec.Insts.CoreConvertAsMutSlice.as_mut A
}

/-- `<Vec<T> as Extend<&T>>::extend`: the elements the iterator yields, copied
and appended in order. It panics past `usize::MAX` elements, as Aeneas's
`extend_from_slice` does. -/
def alloc.vec.Vec.Insts.CoreIterTraitsCollectExtendSharedAT.extend {T : Type _} (_A : Type _)
    {I : Type _} {IntoIter : Type _} (_ : core.marker.Copy T)
    (inst : core.iter.traits.collect.IntoIterator I T IntoIter) (v : alloc.vec.Vec T) (i : I) :
    Result (alloc.vec.Vec T) := do
  let it ← inst.into_iter i
  let l ← alloc.vec.FromIteratorVec.iterToList inst.iteratorInst it []
  if h : v.length + l.length ≤ Usize.max then
    ok (alloc.vec.Vec.from (v.val ++ l) (by simpa [alloc.vec.Vec.length] using h))
  else fail .panic

/-- `impl Extend<&T> for Vec<T>`, as Aeneas translates it. -/
@[reducible]
def alloc.vec.Vec.Insts.CoreIterTraitsCollectExtendSharedAT {T : Type _} (A : Type _)
    (copyInst : core.marker.Copy T) : core.iter.traits.collect.Extend (alloc.vec.Vec T) T := {
  extend := fun {I IntoIter} inst =>
    alloc.vec.Vec.Insts.CoreIterTraitsCollectExtendSharedAT.extend A copyInst (I := I)
      (IntoIter := IntoIter) inst
}

/-- `Vec::into_boxed_slice`: the vector's elements, as a boxed slice. -/
def alloc.vec.Vec.into_boxed_slice {T : Type _} (_A : Type _) (v : alloc.vec.Vec T) :
    Result (Slice T) :=
  ok (alloc.vec.Vec.deref v)
