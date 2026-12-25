module
public import Armv9.Hooks
@[expose] public section

/-! `Uncalled`'s functions, where each stops the run with an error, or does nothing if it cannot
fail. What succeeds beside these calls none that can fail. -/

namespace Trial
open Armv9

@[instance_reducible] def refused [o : Sail.Outside] : Uncalled := by
  apply Uncalled.mk (toOutside := o) <;> intros <;> first | exact () | exact sailThrow (.Error_Undefined ())

end Trial
