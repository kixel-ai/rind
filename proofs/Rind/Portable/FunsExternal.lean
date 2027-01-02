module
public import Rind.Core.Basic
public import Rind.Core.Num
public import Rind.Core.Random
public import Rind.Hide
public import Rind.Portable.Types
public import Rind.Portable.Curve25519.FunsExternal

@[expose] public section
open Aeneas Aeneas.Std Result

set_option linter.dupNamespace false

/-!
The functions the portable translation leaves opaque. No proof assumes anything
about them beyond what each theorem takes as a hypothesis. -/

namespace rind.portable

/-! The entry guard, which reads no input. The values here only let
`Rind.SpecTest.PortableCheck` run the models; no proof can see an `opaque`'s. -/

opaque low.entry.Entry.new_secret : Result low.entry.Entry := ok ⟨true, 0#u32, none⟩

/-- Whether an entry guard is held, which a debug build asserts. -/
opaque low.entry.Entry.assert_held : Result Unit := ok ()

/-- Whether a secret entry guard is held, which a debug build asserts. -/
opaque low.entry.Entry.assert_secret_held : Result Unit := ok ()

opaque low.entry.Entry.new_public : Result low.entry.Entry := ok ⟨false, 0#u32, none⟩

/-- The ML-DSA entry guard takes no input. -/
opaque low.mcdt.Mcdt.enter : Result low.mcdt.Mcdt

/-- What `zeroise` leaves in `v`, as `Rind.X86_64.FunsExternal` models it: no
proof reads a slice after its wipe. -/
opaque low.generic.zeroise.wiped {T : Type _} (v : Slice T) : Slice T := v

/-- `zeroise`, which returns, as `Rind.X86_64.FunsExternal` models it. -/
def low.generic.zeroise.zeroise {T : Type _} (_ZeroableInst : low.generic.zeroise.Zeroable T)
    (v : Slice T) : Result (Slice T) :=
  ok (low.generic.zeroise.wiped v)

/-- Wiping a value, which no proof observes: the translation ignores drops. -/
opaque low.generic.zeroise.zeroise_value {T : Type} (ZeroableInst : low.generic.zeroise.Zeroable T) :
  T → Result T

/-- `ZeroableRef::new`: its value, as `low.generic.zeroise.ZeroableRef` models
it. -/
def low.generic.zeroise.ZeroableRef.new {T : Type} (value : T) :
    Result (low.generic.zeroise.ZeroableRef T) :=
  ok value

end rind.portable
