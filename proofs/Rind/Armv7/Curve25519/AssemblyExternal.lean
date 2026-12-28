module
public import Rind.Armv7.Types
public section
open Aeneas Aeneas.Std Result

namespace rind.armv7

opaque low.arm.curve25519.ladder_neon
  : low.arm.cpu.HaveNeon → Array Std.U8 32#usize → Array Std.U8 32#usize →
    Result (Array Std.U8 32#usize)

end rind.armv7
