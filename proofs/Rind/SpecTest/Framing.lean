module
public import Rind.SpecTest.Core
public import Rind.Exec.Framing

open Aeneas Aeneas.Std rind.spec

@[expose] public section
namespace rind.spec.server

def toU8 (b : List Byte) : List U8 := b.map fun x => ⟨x⟩
def ofU8 (b : List U8) : List Byte := b.map (·.bv)

end rind.spec.server
