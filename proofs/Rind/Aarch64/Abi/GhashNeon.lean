module
public import Rind.AssemblyAxiom
public import Rind.Aarch64.GhashNeonBinding
public import RindIsa.Proven.AArch64.GhashNeon
@[expose] public section

namespace rind.aarch64

open Aeneas Aeneas.Std VG
open rind.aarch64.asm

/-- Both routines run on Arm's Sail model from their loaded words. The Rust
wrapper skips an empty fold, and Rust bounds the blocks as for `VpaesLinked`. -/
inductive GhashNeonLinked : {α : Type} → ArmPilot.Routine.SailCall α → Prop where
  | init (h : Std.Array U64 2#usize) : GhashNeonLinked (ghashNeon.initCall h)
  | ghash (xi t) (bs : Slice vpaes.Block) (hne : 0 < bs.length) (hn : 16 * bs.length < 2 ^ 63) :
      GhashNeonLinked (ghashNeon.ghashCall xi t bs)

-- Pin the programs used by these hand-written calls to the release inventory.
example : (registered_sail_program% "rind::low::aarch64::ghash_neon_armv8::gcm_init_neon") =
    Rind.AArch64.GhashNeon.init := rfl
example : (registered_sail_program% "rind::low::aarch64::ghash_neon_armv8::gcm_ghash_neon") =
    Rind.AArch64.GhashNeon.prog := rfl

axiom aapcs64_call.ghashneon {α} {c : ArmPilot.Routine.SailCall α} :
    GhashNeonLinked c → abi.Sound c

end rind.aarch64
