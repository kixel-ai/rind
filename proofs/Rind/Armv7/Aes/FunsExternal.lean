module
public import Rind.Armv7.Funs
public import Rind.Armv7.Aes.Types
public import Rind.Armv7.AesNohwCbcModel
@[expose] public section

/-! Portable CBC loops are modelled over the translated batch cipher in
Rind.Armv7.AesNohwCbcModel. -/
