module
public import Rind.Armv7.Curve25519.AssemblyExternal
public import Rind.Armv7.DerLink
public import Rind.Armv7.Funs
public import Rind.Armv7.Curve25519.Types
public section
open Aeneas Aeneas.Std Result

namespace rind.armv7.curve25519

/-! fiat-crypto's field and scalar arithmetic, whose contracts are the axioms
of `Rind.Armv7.Curve25519.Fiat`. -/

-- COPY-BEGIN field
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
-- COPY-END field

-- COPY-BEGIN scalar
namespace low.portable.curve25519.scalar

/-- A scalar's limbs in the Montgomery domain. -/
local notation "Mont" => fiat_25519_scalar_montgomery_domain_field_element

opaque fiat_25519_scalar_add : Mont → Mont → Mont → Result Mont
opaque fiat_25519_scalar_mul : Mont → Mont → Mont → Result Mont

end low.portable.curve25519.scalar
-- COPY-END scalar

end rind.armv7.curve25519
