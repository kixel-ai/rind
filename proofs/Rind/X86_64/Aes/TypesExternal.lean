module
public import Rind.X86_64.AesOps.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace rind.x86_64.aes

/-- The marker types are empty Rust enums, which Aeneas omits from the
translation because they carry no values. -/
inductive cipher.Aes128 : Type where
inductive cipher.Aes192 : Type where
inductive cipher.Aes256 : Type where

end rind.x86_64.aes
