module
public import Rind.Abi
public import Rind.X86_64.GhashSsse3Layout
public import Rind.X86_64.AesOps.AssemblyExternal
@[expose] public section

namespace rind.x86_64.ssse3
open Aeneas Aeneas.Std Result rind.vale rind.simd
open rind.x86_64.aes low.x86_64.ghash_ssse3_x86_64

/-- The state is read and written at the original RDI. The table
and the input are read-only, and RCX counts bytes. -/
def invocation (xi : Std.Array U8 16#usize) (t : Ssse3Table)
    (bs : Slice (Std.Array U8 16#usize)) (len : BitVec 64) :
    abi.Call Rind.X86_64.isa (Std.Array U8 16#usize) where
  rust := gcm_ghash_ssse3 xi t bs len
  code := Rind.X86_64.GhashSsse3.prog
  entry := fun s => s.vg.gpr .rcx = len ∧
    Call s (tableRow t) (blockBE xi.val) (bs.val.map fun b => blockBE b.val)
  frame := fun s u => ∃ value, frame u = frame (store s value)
  output := fun s u r => loadBytes r.val = u.vg.mem.readW (s.vg.gpr .rdi) 128

end rind.x86_64.ssse3
