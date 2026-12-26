module
public import Rind.AssemblyAxiom
public import Rind.Aarch64.AesGcmShortBinding
public import RindIsa.Proven.AArch64.AesGcmShort
@[expose] public section

namespace rind.aarch64

open Aeneas Aeneas.Std VG
open rind.aarch64.asm

/-- Each routine runs on Arm's Sail model from its loaded words. GCM bounds
the AAD and the message below 2^61 bytes each. The 2^63 that Rust gives a
slice would not do for two: they could fill memory and leave no room for the
keys, so no state would meet `entry` and the rule would prove anything. -/
inductive AesGcmShortLinked : {α : Type} → ArmPilot.Routine.SailCall α → Prop where
  | short {N f dec} (h : gcmShort.Linked (N := N) f dec) (lo hi keys table) (aad inout : Slice U8)
      (ha : aad.length < 2 ^ 61) (hn : inout.length < 2 ^ 61) :
      AesGcmShortLinked (gcmShort.call f dec lo hi keys table aad inout)

-- Pin the programs used by these hand-written calls to the release inventory.
example : (registered_sail_program% "rind::low::aarch64::aes_gcm_short::aes128_gcm_short_seal") =
    Rind.AArch64.AesGcmShort.prog false 10 := rfl
example : (registered_sail_program% "rind::low::aarch64::aes_gcm_short::aes128_gcm_short_open") =
    Rind.AArch64.AesGcmShort.prog true 10 := rfl
example : (registered_sail_program% "rind::low::aarch64::aes_gcm_short::aes192_gcm_short_seal") =
    Rind.AArch64.AesGcmShort.prog false 12 := rfl
example : (registered_sail_program% "rind::low::aarch64::aes_gcm_short::aes192_gcm_short_open") =
    Rind.AArch64.AesGcmShort.prog true 12 := rfl
example : (registered_sail_program% "rind::low::aarch64::aes_gcm_short::aes256_gcm_short_seal") =
    Rind.AArch64.AesGcmShort.prog false 14 := rfl
example : (registered_sail_program% "rind::low::aarch64::aes_gcm_short::aes256_gcm_short_open") =
    Rind.AArch64.AesGcmShort.prog true 14 := rfl

axiom aapcs64_call.aesgcmshort {α} {c : ArmPilot.Routine.SailCall α} :
    AesGcmShortLinked c → abi.Sound c

end rind.aarch64
