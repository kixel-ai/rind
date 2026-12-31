module
public import Rind.Mcu.Types
@[expose] public section

namespace rind.mcu.aes

/-- The marker types are empty Rust enums, which Aeneas omits from the
translation because they carry no values. -/
inductive cipher.Aes128 : Type where
inductive cipher.Aes192 : Type where
inductive cipher.Aes256 : Type where

end rind.mcu.aes
