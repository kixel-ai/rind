module
public import Aeneas
public import VerifiedGarbage.TCB.Mem
@[expose] public section

open Aeneas Aeneas.Std
namespace rind.spec

/-- Bytes as VG's specs take them. -/
def bvs (l : List U8) : List VG.Byte := l.map (·.bv)

namespace vg

/-- Words as memory holds them: each one's little-endian bytes. -/
def wordBytes (ws : List U32) : List (BitVec 8) := (ws.map (·.bv)).flatMap BitVec.toLEBytes

end vg
end rind.spec
