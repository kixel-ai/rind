module
public import Rind.Exec.Prelude
@[expose] public section

namespace rind.spec

open rind.exec

def leNumC (bs : List Byte) : Nat := exec.digits 256 (bs.map BitVec.toNat)

def leBytesC (k n : Nat) : List Byte :=
  (List.range k).map fun i => BitVec.ofNat 8 (n / 256 ^ i)

end rind.spec
