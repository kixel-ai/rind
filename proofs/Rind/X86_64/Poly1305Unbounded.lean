module
public import Rind.X86_64.Poly1305Choice
public import Rind.X86_64.Poly1305Finish
public import Rind.X86_64.Poly1305Update
@[expose] public section

/-! The dispatch and closures quoted in Poly1305Drivers, above the translated
scalar and SIMD methods. Each call uses its own slice length for the cutover.
No bound on the sum of those lengths is needed. -/

open rind.spec Aeneas Aeneas.Std Result rind.spec.poly1305.simd
namespace rind.x86_64.poly_simd
open rind.x86_64.chacha20 low.generic.poly1305_simd

inductive Unbounded where
  | scalar (p : low.generic.poly1305.Poly1305)
  | simd (o : Layout) (s : State)

namespace Unbounded

def new (key : Std.Array U8 32#usize) : Result Unbounded := do
  let mode ← choose
  match mode with
  | none => do
    let q ← low.generic.poly1305.Poly1305.new key
    ok (.scalar q)
  | some o => do
    let q ← State.new key
    ok (.simd o q)

def update (s : Unbounded) (bytes : Slice U8) : Result Unbounded := do
  match s with
  | .scalar p => do
    let q ← p.add_bytes bytes
    ok (.scalar q)
  | .simd o p => do
    let q ← p.add_bytes driver bytes o
    ok (.simd o q)

def finish : Unbounded → Result (Std.Array U8 16#usize)
  | .scalar p => p.finish
  | .simd _ p => p.finish

def Tracks (key msg : List (BitVec 8)) : Unbounded → Prop
  | .scalar p => poly_scalar.Streaming key msg p
  | .simd _ p => Valid key msg p

theorem new_spec (runs : ∃ o, choose = ok o) (k : Std.Array U8 32#usize) :
    new k ⦃ s => Tracks (spec.bvs k.val) [] s ⦄ := by
  obtain ⟨o,ho⟩ := runs
  simp only [new,ho,bind_ok]
  cases o with
  | none =>
    apply WP.spec_bind (poly_scalar.new_spec k)
    intro p hp
    exact (WP.spec_ok _).2 hp
  | some o =>
    apply WP.spec_bind (start_spec k)
    intro p hp
    exact (WP.spec_ok _).2 hp

theorem update_spec {key msg s} (hs : Tracks key msg s) (bytes : Slice U8) :
    s.update bytes ⦃ out => Tracks key (msg ++ spec.bvs bytes.val) out ⦄ := by
  cases s with
  | scalar p =>
    apply WP.spec_bind (poly_scalar.update_spec p _ _ bytes hs)
    intro q hq
    exact (WP.spec_ok _).2 hq
  | simd o p =>
    apply WP.spec_bind (add_spec o p _ _ bytes hs)
    intro q hq
    exact (WP.spec_ok _).2 hq

theorem finish_spec {key msg s} (hs : Tracks key msg s) :
    s.finish ⦃ t => spec.bvs t.val = poly1305.mac key msg ⦄ := by
  cases s with
  | scalar p => exact poly_simd.finish_spec p key msg hs
  | simd o p => exact poly_simd.finish_spec p.scalar key msg ((show Valid key msg p from hs).1)

def updates (s : Unbounded) : List (Slice U8) → Result Unbounded
  | [] => ok s
  | x::xs => do
    let q ← s.update x
    updates q xs

theorem updates_spec {key msg s} (hs : Tracks key msg s) (xs : List (Slice U8)) :
    updates s xs ⦃ out => Tracks key (msg ++ spec.bvs (xs.flatMap (·.val))) out ⦄ := by
  induction xs generalizing s msg with
  | nil => simpa [updates,spec.bvs]
  | cons x xs ih =>
    unfold updates
    apply WP.spec_bind (update_spec hs x)
    intro q hq
    simpa only [List.flatMap_cons,spec.bvs,List.map_append,List.append_assoc] using ih hq

/-- RFC 8439 for any sequence of updates, including an incomplete last block. -/
theorem mac_spec (runs : ∃ o, choose = ok o) (k : Std.Array U8 32#usize) (xs : List (Slice U8)) :
    (do
      let s ← new k
      let q ← updates s xs
      finish q) ⦃ t =>
      spec.bvs t.val = poly1305.mac (spec.bvs k.val) (spec.bvs (xs.flatMap (·.val))) ⦄ := by
  apply WP.spec_bind (new_spec runs k)
  intro s hs
  apply WP.spec_bind (updates_spec hs xs)
  intro q hq
  exact finish_spec hq

end Unbounded
end rind.x86_64.poly_simd
