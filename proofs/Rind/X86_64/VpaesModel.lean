module
public import Rind.X86_64.AesOps.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace rind.x86_64
namespace low.x86_64.vpaes_x86_64

/-! The raw vpaes assembly calls and the tiny pointer adapters are opaque.
Aeneas translates the key constructors, block operations, CTR and CBC wrappers.
-/
opaque set_encrypt_key_asm : Slice U8 → Std.U32 → VpaesKey → Result (Std.I32 × VpaesKey)
opaque set_decrypt_key_asm : Slice U8 → Std.U32 → VpaesDecKey → Result (Std.I32 × VpaesDecKey)
opaque encrypt_asm : VpaesKey → Std.Array U8 16#usize → Std.Array U8 16#usize →
  Result (Std.Array U8 16#usize)
opaque decrypt_asm : VpaesDecKey → Std.Array U8 16#usize → Result (Std.Array U8 16#usize)
opaque ctr32_asm : VpaesKey → Std.Array U8 16#usize → Slice (Std.Array U8 16#usize) →
  Result (Slice (Std.Array U8 16#usize))
opaque cbc_encrypt_asm : Slice (Std.Array U8 16#usize) → VpaesKey → Std.Array U8 16#usize →
  Result (Slice (Std.Array U8 16#usize) × Std.Array U8 16#usize)
opaque cbc_decrypt_asm : Slice (Std.Array U8 16#usize) → VpaesDecKey → Std.Array U8 16#usize →
  Result (Slice (Std.Array U8 16#usize) × Std.Array U8 16#usize)

end low.x86_64.vpaes_x86_64
end rind.x86_64
