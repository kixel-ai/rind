module
public import Rind.X86_64.Aes.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/- The shared System V ABI names these calls. Keep their signatures below
the translated functions so changes to AES loops leave unrelated callers cached. -/

namespace rind.x86_64.aes

/-- One call to rind's VAES CBC decryption program on whole blocks. -/
opaque low.x86_64.aes_cbc.vaes_decrypt
  : low.x86_64.aes.HwDecKey → low.x86_64.cpu.HaveVaesForAesCbc → Std.Array Std.U8 16#usize →
    Slice (Std.Array Std.U8 16#usize) → Result (Slice (Std.Array Std.U8 16#usize))

/-- aws-lc's SSSE3 GHASH, which folds at least one whole block into the state. -/
opaque low.x86_64.ghash_ssse3_x86_64.ghash_call :
  Std.Array U8 16#usize → low.x86_64.ghash_ssse3_x86_64.Ssse3Table →
    Slice (Std.Array U8 16#usize) → Result (Std.Array U8 16#usize)

end rind.x86_64.aes
