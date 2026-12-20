module
public import Rind.Aarch64.VgChaCha20
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec
noncomputable section
namespace rind.aarch64.poly_simd
def choose : Result (Option Unit) := ok (some ())
theorem choose_spec (_h : RunsCipher) : ∃ o, choose = ok o := ⟨some (), rfl⟩
axiom Unbounded : Type
namespace Unbounded
axiom new (key : Std.Array U8 32#usize) : Result Unbounded
axiom update (s : Unbounded) (bytes : Slice U8) : Result Unbounded
axiom finish (s : Unbounded) : Result (Std.Array U8 16#usize)
axiom updates (s : Unbounded) : List (Slice U8) → Result Unbounded
axiom Tracks (key msg : List (BitVec 8)) : Unbounded → Prop
axiom new_spec (runs : ∃ o, choose = ok o) (k : Std.Array U8 32#usize) :
    new k ⦃ s => Tracks (spec.bvs k.val) [] s ⦄
axiom update_spec {key msg s} (hs : Tracks key msg s) (bytes : Slice U8) :
    update s bytes ⦃ out => Tracks key (msg ++ spec.bvs bytes.val) out ⦄
axiom finish_spec {key msg s} (hs : Tracks key msg s) :
    finish s ⦃ t => spec.bvs t.val = poly1305.mac key msg ⦄
axiom mac_spec (runs : ∃ o, choose = ok o) (k : Std.Array U8 32#usize) (xs : List (Slice U8)) :
    (do
      let s ← new k
      let q ← updates s xs
      finish q) ⦃ t =>
      spec.bvs t.val = poly1305.mac (spec.bvs k.val) (spec.bvs (xs.flatMap (·.val))) ⦄
end Unbounded
end rind.aarch64.poly_simd
