module
public import Rind.Abi
public import Rind.BytesLayout
public import Rind.GcmSpec
public import Rind.Aarch64.Aes.AssemblyExternal
public import Rind.Aarch64.SailCallLayout
public import Rind.Aarch64.SailMachineLayout
public import VerifiedGarbage.TCB.AArch64.Target
@[expose] public section

/-! The AES and GHASH bindings share the representation of 16-byte blocks. -/
open Aeneas Aeneas.Std

namespace rind.aarch64

abbrev vpaes.Block := Std.Array U8 16#usize

/-- Two little-endian words as one 16-byte load. -/
def ghashNeon.pair (w : Std.Array U64 2#usize) : BitVec 128 := w.val[1]!.bv ++ w.val[0]!.bv

end rind.aarch64
