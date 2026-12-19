module
public import Rind.Core
public import Rind.X86_64.FunsExternal
public import Rind.X86_64.P448.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace rind.x86_64.p448

/- Only Ed448 field equality uses these comparison models. X448 calls the
target's translated ct_equal directly on the serialized result. -/
def U64.Insts.RindLowCtOpaque.opaque (x : Std.U64) : Result Std.U64 := ok x

def low.entry.Entry.assert_held : Result Unit := ok ()

-- Use the very same opaque functions as the generated assembly contracts.
abbrev low.x86_64.cpu.ct_compare_16 := rind.x86_64.low.x86_64.cpu.ct_compare_16
abbrev low.x86_64.cpu.ct_compare_bytes := rind.x86_64.low.x86_64.cpu.ct_compare_bytes

opaque low.p448.fiat.fiat_p448_add :
  low.p448.fiat.fiat_p448_loose_field_element →
  low.p448.fiat.fiat_p448_tight_field_element →
  low.p448.fiat.fiat_p448_tight_field_element →
  Result low.p448.fiat.fiat_p448_loose_field_element

opaque low.p448.fiat.fiat_p448_sub :
  low.p448.fiat.fiat_p448_loose_field_element →
  low.p448.fiat.fiat_p448_tight_field_element →
  low.p448.fiat.fiat_p448_tight_field_element →
  Result low.p448.fiat.fiat_p448_loose_field_element

opaque low.p448.fiat.fiat_p448_opp :
  low.p448.fiat.fiat_p448_loose_field_element →
  low.p448.fiat.fiat_p448_tight_field_element →
  Result low.p448.fiat.fiat_p448_loose_field_element

opaque low.p448.fiat.fiat_p448_carry :
  low.p448.fiat.fiat_p448_tight_field_element →
  low.p448.fiat.fiat_p448_loose_field_element →
  Result low.p448.fiat.fiat_p448_tight_field_element

opaque low.p448.fiat.fiat_p448_relax :
  low.p448.fiat.fiat_p448_loose_field_element →
  low.p448.fiat.fiat_p448_tight_field_element →
  Result low.p448.fiat.fiat_p448_loose_field_element

opaque low.p448.fiat.fiat_p448_selectznz :
  Std.Array Std.U64 8#usize → Std.U8 →
  Std.Array Std.U64 8#usize → Std.Array Std.U64 8#usize →
  Result (Std.Array Std.U64 8#usize)

opaque low.p448.fiat.fiat_p448_from_bytes :
  low.p448.fiat.fiat_p448_tight_field_element →
  Std.Array Std.U8 56#usize →
  Result low.p448.fiat.fiat_p448_tight_field_element

opaque low.p448.fiat.fiat_p448_to_bytes :
  Std.Array Std.U8 56#usize →
  low.p448.fiat.fiat_p448_tight_field_element →
  Result (Std.Array Std.U8 56#usize)

end rind.x86_64.p448
