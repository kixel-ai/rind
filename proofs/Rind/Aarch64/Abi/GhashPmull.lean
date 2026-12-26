module
public import Rind.AssemblyAxiom
public import Rind.Aarch64.GhashPmullBinding
public import RindIsa.Proven.AArch64.GhashPmull
@[expose] public section

namespace rind.aarch64

open Aeneas Aeneas.Std VG
open rind.aarch64.asm

/-- Both routines run on Arm's Sail model from their loaded words. Rust bounds
the blocks as for `VpaesLinked`. -/
inductive GhashPmullLinked : {α : Type} → ArmPilot.Routine.SailCall α → Prop where
  | init (h : vpaes.Block) : GhashPmullLinked (ghashPmull.initCall h)
  | ghash (xi t) (bs : Slice vpaes.Block) (hn : 16 * bs.length < 2 ^ 63) :
      GhashPmullLinked (ghashPmull.ghashCall xi t bs)

-- Pin the programs used by these hand-written calls to the release inventory.
example : (registered_sail_program% "rind::low::aarch64::ghash_pmull::gcm_init_pmull") =
    Rind.AArch64.GhashPmull.init := rfl
example : (registered_sail_program% "rind::low::aarch64::ghash_pmull::gcm_ghash_pmull") =
    Rind.AArch64.GhashPmull.prog := rfl

axiom aapcs64_call.ghashpmull {α} {c : ArmPilot.Routine.SailCall α} :
    GhashPmullLinked c → abi.Sound c

end rind.aarch64
