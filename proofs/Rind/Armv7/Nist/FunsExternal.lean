module
public import Rind.Armv7.Funs
public import Rind.Armv7.Nist.Types
@[expose] public section
open Aeneas Aeneas.Std Result

namespace rind.armv7.nist

/-- The empty register barrier returns its input unchanged. -/
def low.ct.opaque_u32 (x : U32) : Result U32 := ok x

namespace low.generic.limb32

/-- Eight little-endian 32-bit limbs in the generated P-256 APIs. -/
abbrev Limbs := Std.Array U32 8#usize

opaque fiat_p256.fiat_p256_add : Limbs → Limbs → Limbs → Result Limbs
opaque fiat_p256.fiat_p256_sub : Limbs → Limbs → Limbs → Result Limbs
opaque fiat_p256.fiat_p256_opp : Limbs → Limbs → Result Limbs
opaque fiat_p256.fiat_p256_to_montgomery : Limbs → Limbs → Result Limbs
opaque fiat_p256.fiat_p256_from_montgomery : Limbs → Limbs → Result Limbs
opaque fiat_p256.fiat_p256_nonzero : U32 → Limbs → Result U32
opaque fiat_p256.fiat_p256_selectznz : Limbs → U8 → Limbs → Limbs → Result Limbs
opaque fiat_p256_scalar.fiat_p256_scalar_add : Limbs → Limbs → Limbs → Result Limbs
opaque fiat_p256_scalar.fiat_p256_scalar_to_montgomery : Limbs → Limbs → Result Limbs
opaque fiat_p256_scalar.fiat_p256_scalar_from_montgomery : Limbs → Limbs → Result Limbs

end low.generic.limb32

end rind.armv7.nist
