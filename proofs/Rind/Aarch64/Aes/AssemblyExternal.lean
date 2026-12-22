module
public import Rind.Aarch64.Aes.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace rind.aarch64.aes

/- The AAPCS64 bindings in `VpaesBinding` and `GhashPmullBinding` quote these
raw-pointer calls.
Aeneas translates the key constructors, block operations, CTR and CBC
wrappers, and the GHASH table and fold around them. -/

namespace low.aarch64.vpaes_armv8

opaque set_encrypt_key_asm : Slice U8 → Std.U32 → VpaesKey → Result (Std.I32 × VpaesKey)
opaque set_decrypt_key_asm : Slice U8 → Std.U32 → VpaesDecKey → Result (Std.I32 × VpaesDecKey)
opaque encrypt_asm : VpaesKey → Std.Array U8 16#usize → Std.Array U8 16#usize →
  Result (Std.Array U8 16#usize)
opaque decrypt_asm : VpaesDecKey → Std.Array U8 16#usize → Result (Std.Array U8 16#usize)
opaque ctr32_asm : VpaesKey → Std.Array U8 16#usize → Slice (Std.Array U8 16#usize) →
  Result (Slice (Std.Array U8 16#usize))
opaque cbc_asm {K : Type} : Slice (Std.Array U8 16#usize) → Usize → K → Std.Array U8 16#usize →
  Std.I32 → Result (Slice (Std.Array U8 16#usize) × Std.Array U8 16#usize)

end low.aarch64.vpaes_armv8

namespace low.aarch64.ghash_neon_armv8

opaque init_asm : NeonTable → Std.Array U64 2#usize → Result NeonTable
opaque ghash_asm : Std.Array U8 16#usize → NeonTable → Slice (Std.Array U8 16#usize) →
  Result (Std.Array U8 16#usize)

end low.aarch64.ghash_neon_armv8

namespace low.aarch64.ghash_pmull

opaque init_asm : Std.Array (Std.Array U64 2#usize) 12#usize → Std.Array U8 16#usize →
  Result (Std.Array (Std.Array U64 2#usize) 12#usize)
opaque ghash_asm : Std.Array U8 16#usize → Std.Array (Std.Array U64 2#usize) 12#usize →
  Slice (Std.Array U8 16#usize) → Result (Std.Array U8 16#usize)

end low.aarch64.ghash_pmull

end rind.aarch64.aes
