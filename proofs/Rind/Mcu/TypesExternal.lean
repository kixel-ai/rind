module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-! The rind types the translation for 32-bit microcontrollers leaves opaque. -/

namespace rind.mcu

/-- The entry guard every operation holds, which changes no value and which no
model reads. -/
structure low.entry.Entry where

end rind.mcu
