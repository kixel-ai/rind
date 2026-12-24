module
public import Rind.X86_64.AesOps.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-! The GHASH assembly, which `HashBlocksBridge` and `GhashSsse3Ffi` specify. -/

namespace rind.x86_64

/-- The PCLMULQDQ block on one or more blocks. -/
opaque low.x86_64.ghash.hash_blocks :
  Std.Array U8 16#usize → Std.Array (Std.Array U8 16#usize) 8#usize → Slice (Std.Array U8 16#usize) →
    Result (Std.Array U8 16#usize)

/-- The powers H^8 down to H of the key H in the table's last row. -/
opaque low.x86_64.ghash.key_powers :
  Std.Array (Std.Array U8 16#usize) 8#usize → Result (Std.Array (Std.Array U8 16#usize) 8#usize)

/-- aws-lc's SSSE3 GHASH, which folds at least one whole block into the state. -/
opaque low.x86_64.ghash_ssse3_x86_64.ghash_call :
  Std.Array U8 16#usize → low.x86_64.ghash_ssse3_x86_64.Ssse3Table →
    Slice (Std.Array U8 16#usize) → Result (Std.Array U8 16#usize)

end rind.x86_64
