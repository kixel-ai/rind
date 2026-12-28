module
public import Rind.X86_64.Registry
public import Rind.X86_64.AsmLayout
public import Rind.X86_64.AesCbcVaesBinding
public import RindIsa.Proven.X86_64.VaesCbc
@[expose] public section

namespace rind.x86_64

open Aeneas Aeneas.Std VG
open rind.x86_64.asm

inductive VaesCbcLinked : {α : Type} → abi.Call I α → Prop where
  | vaesCbc (k token iv) (blocks : CbcBlocks) (hn : 16 * blocks.length ≤ Usize.max / 2) :
      VaesCbcLinked (vaesCbcCall k token iv blocks)

-- Pin the programs used by these hand-written calls to the release inventory.
example : (registered_program% "rind::low::x86_64::aes_cbc::aes_cbc_decrypt_vaes") =
    Rind.X86_64.AesCbcVaes.prog := rfl

axiom sysv_x86_64_call.vaescbc {α} {c : abi.Call I α} :
    VaesCbcLinked c → abi.Sound c

end rind.x86_64
