module
public import Rind.AssemblyAxiom
public import Rind.X86_64.AsmLayout
public import Rind.X86_64.GhashSsse3Binding
public import RindIsa.Proven.X86_64.Ghash
@[expose] public section

namespace rind.x86_64

open Aeneas Aeneas.Std VG
open rind.x86_64.asm

inductive GhashLinked : {α : Type} → abi.Call I α → Prop where
  | ghash (xi t) (bs : Slice (Std.Array U8 16#usize)) (len : BitVec 64)
      (hne : 0 < bs.length) (hlen : len.toNat = 16 * bs.length) (hobj : len.toNat < 2 ^ 63) :
      GhashLinked (ssse3.invocation xi t bs len)

-- Pin the programs used by these hand-written calls to the release inventory.
example : (registered_program% "rind::low::x86_64::ghash_ssse3_x86_64::gcm_ghash_ssse3") =
    Rind.X86_64.GhashSsse3.prog := rfl

axiom sysv_x86_64_call.ghash {α} {c : abi.Call I α} :
    GhashLinked c → abi.Sound c

end rind.x86_64
