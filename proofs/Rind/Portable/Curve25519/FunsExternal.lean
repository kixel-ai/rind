module
public import Rind.Portable.Types
public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace rind.portable

/-! fiat-crypto's field and scalar arithmetic, whose contracts are the axioms
of `Rind.Portable.Curve25519Fiat`. -/

namespace low.portable.curve25519.field

/-- A field element within the tight bounds, by its limbs. -/
local notation "Tight" => fiat_25519_tight_field_element
/-- A field element within the loose bounds, by its limbs. -/
local notation "Loose" => fiat_25519_loose_field_element

opaque fiat_25519_add : Loose → Tight → Tight → Result Loose
opaque fiat_25519_sub : Loose → Tight → Tight → Result Loose
opaque fiat_25519_opp : Loose → Tight → Result Loose
opaque fiat_25519_carry : Tight → Loose → Result Tight
opaque fiat_25519_carry_mul : Tight → Loose → Loose → Result Tight
opaque fiat_25519_carry_square : Tight → Loose → Result Tight
opaque fiat_25519_carry_scmul_121666 : Tight → Loose → Result Tight
opaque fiat_25519_to_bytes : Std.Array U8 32#usize → Tight → Result (Std.Array U8 32#usize)
opaque fiat_25519_from_bytes : Tight → Std.Array U8 32#usize → Result Tight

end low.portable.curve25519.field

end rind.portable
