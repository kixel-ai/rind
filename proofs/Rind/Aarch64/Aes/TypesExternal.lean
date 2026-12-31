module
public import Rind.Aarch64.Types
public import Rind.Vale
@[expose] public section

namespace rind.aarch64.aes

/-- The marker types are empty Rust enums, which Aeneas omits from the
translation because they carry no values. -/
inductive cipher.Aes128 : Type where
inductive cipher.Aes192 : Type where
inductive cipher.Aes256 : Type where

end rind.aarch64.aes
