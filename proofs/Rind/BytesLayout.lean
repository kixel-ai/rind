module
public import Aeneas
@[expose] public section

open Aeneas Aeneas.Std
namespace rind.spec

/-- A byte array's bytes. -/
def bvs (l : List U8) : List (BitVec 8) := l.map (·.bv)

namespace vg

/-- Words as memory holds them: each one's little-endian bytes. -/
def wordBytes (ws : List U32) : List (BitVec 8) := (ws.map (·.bv)).flatMap BitVec.toLEBytes

end vg
end rind.spec
