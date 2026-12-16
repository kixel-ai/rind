module

public import VerifiedGarbage.Impl.Sm4.AArch64.Cbc
public import VerifiedGarbage.Impl.Modes.AArch64.Ecb

/-!
# SM4-ECB on AArch64

`ecbFew d(schedule = x0, data = x1, n = x2, scratch = x3)` is
`vg_sm4_ecb_encrypt` or `vg_sm4_ecb_decrypt` with its working space in the
scratch buffer: the modes' generic ECB (`Impl/Modes/AArch64/Ecb.lean`), for
fewer than seven blocks (`few7`, on `x2`) over the one-block core of the
direction, otherwise over the bitsliced core, sixteen blocks at a time. Only
`n` decides which.
-/

@[expose] public section

namespace VG.Impl.Sm4.AArch64

open VG.AArch64
open VG.Spec.Sm4 (Direction)

/-- ECB encryption one block at a time (schedule = x0, data = x1, n = x2,
scratch = x3). -/
def ecbShortEncrypt : Prog isa := Serial.core.ecb .x1 .x2 .x3

/-- ECB decryption one block at a time. -/
def ecbShortDecrypt : Prog isa := Serial.decCore.ecb .x1 .x2 .x3

def ecbShort : Direction → Prog isa
  | .encrypt => ecbShortEncrypt
  | .decrypt => ecbShortDecrypt

/-- The bitsliced core's direction. -/
def callDir : Direction → Dir
  | .encrypt => .encrypt
  | .decrypt => .decrypt

/-- ECB sixteen blocks at a time. -/
def ecbLong (d : Direction) : Prog isa := (dirCore (callDir d)).ecb .x1 .x2 .x3

/-- `vg_sm4_ecb_encrypt` or `vg_sm4_ecb_decrypt`. -/
def ecbFew (d : Direction) : Prog isa := few7 .x2 (ecbShort d) (ecbLong d)

end VG.Impl.Sm4.AArch64
