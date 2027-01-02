module
public import Rind.Core.Basic
public import Rind.Core.Num
public import Rind.Core.Random
public import Rind.Hide
public import Rind.Mcu.Types
public import Rind.Mcu.Hash.FunsExternal

@[expose] public section
open Aeneas Aeneas.Std Result

set_option linter.dupNamespace false

/-!
The functions the translation for 32-bit microcontrollers leaves opaque. No proof
assumes anything about them beyond what each theorem takes as a hypothesis. -/

namespace rind.mcu

/-! The entry guard, which reads no input. The values here only let
`Rind.SpecTest.McuCheck` run the models; no proof can see an `opaque`'s. -/

opaque low.entry.Entry.new_secret : Result low.entry.Entry := ok ⟨true, 0#u32⟩
opaque low.entry.Entry.new_public : Result low.entry.Entry := ok ⟨false, 0#u32⟩

/-- Whether an entry guard is held, which a debug build asserts. -/
opaque low.entry.Entry.assert_held : Result Unit := ok ()

/-- The wipe in Poly1305's drop. Aeneas ignores drops. -/
opaque low.generic.zeroise.zeroise_value {T : Type} (ZeroableInst : low.generic.zeroise.Zeroable T) :
  T → Result T

/-- What `zeroise` leaves in `v`, as `Rind.X86_64.FunsExternal` models it: no
proof reads a slice after its wipe. -/
opaque low.generic.zeroise.wiped {T : Type _} (v : Slice T) : Slice T := v

/-- `zeroise`, which returns, as `Rind.X86_64.FunsExternal` models it. -/
def low.generic.zeroise.zeroise {T : Type _} (_ZeroableInst : low.generic.zeroise.Zeroable T)
    (v : Slice T) : Result (Slice T) :=
  ok (low.generic.zeroise.wiped v)

end rind.mcu
