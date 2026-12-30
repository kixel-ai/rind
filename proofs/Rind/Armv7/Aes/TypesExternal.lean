module
public import Rind.Armv7.Types
@[expose] public section

namespace rind.armv7.aes

/-- The marker types are empty Rust enums, which Aeneas omits from the
translation because they carry no values. -/
inductive cipher.Aes128 : Type where
inductive cipher.Aes192 : Type where
inductive cipher.Aes256 : Type where

end rind.armv7.aes
