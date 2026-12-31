module
public import Rind.Portable.Funs
public import Rind.Portable.DerLink
public import Rind.Portable.Edwards32.Types
@[expose] public section
open Aeneas Aeneas.Std Result

namespace rind.portable.edwards32

-- COPY-BEGIN zeroise-value
/-- Wiping a value, which no proof observes: the translation ignores drops. -/
opaque low.generic.zeroise.zeroise_value {T : Type} (ZeroableInst : low.generic.zeroise.Zeroable T) :
  T → Result T
-- COPY-END zeroise-value

/-- What `zeroise` leaves in `v`, as `Rind.X86_64.FunsExternal` models it: no
proof reads a slice after its wipe. -/
opaque low.generic.zeroise.wiped {T : Type _} (v : Slice T) : Slice T := v

/-- `zeroise`, which returns, as `Rind.X86_64.FunsExternal` models it. -/
def low.generic.zeroise.zeroise {T : Type _} (_ZeroableInst : low.generic.zeroise.Zeroable T)
    (v : Slice T) : Result (Slice T) :=
  ok (low.generic.zeroise.wiped v)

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

namespace low.portable.curve25519.scalar

/-- A scalar's limbs in the Montgomery domain. -/
local notation "Mont" => fiat_25519_scalar_montgomery_domain_field_element

opaque fiat_25519_scalar_add : Mont → Mont → Mont → Result Mont
opaque fiat_25519_scalar_mul : Mont → Mont → Mont → Result Mont

end low.portable.curve25519.scalar

end rind.portable.edwards32
