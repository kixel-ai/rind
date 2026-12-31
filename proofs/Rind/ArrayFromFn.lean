module
public import Rind.Core.Basic
public section
open Aeneas Aeneas.Std Result

namespace rind

/-- `core::array::from_fn` of a closure that leaves its state: element `k`
is what the closure returns for `k`. -/
theorem from_fn_spec {T F : Type} [Inhabited T] (N : Usize) (n : Nat) (hn : N.val = n)
    (inst : core.ops.function.FnMut F Usize T) (f : F) (P : Nat → T → Prop)
    (hcall : ∀ i : Usize, i.val < n → inst.call_mut f i ⦃ r => r.2 = f ∧ P i.val r.1 ⦄) :
    core.array.from_fn N inst f ⦃ a => ∀ k < n, P k a.val[k]! ⦄ := by
  subst hn
  apply WP.spec_mono (core.array.from_fn.spec_stateless_getElem! N inst f P ?_)
  · intro a ha k hk
    simpa using ha k hk
  · exact fun i hi => WP.spec_mono (hcall i hi) fun _ h => ⟨h.2, h.1⟩

end rind
