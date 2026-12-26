module
public import RindIsa.X86_64
@[expose] public section

namespace Rind.X86_64

/-- A function rind proves in its model of x86_64, its body's program, its
return's bytes (`repRet` or `plainRet`), and the statics it reads: each its
name in the program, its Rust path, and the words it begins with. -/
structure Proven where
  path : String
  prog : VG.Prog isa
  ret : List Nat
  statics : List (String × String × List (BitVec 64))
  locals : List Local := []

end Rind.X86_64
