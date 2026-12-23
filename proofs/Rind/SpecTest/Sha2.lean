module
public import Rind.Sha2
public import Rind.Exec.Sha2Test
@[expose] public section

open Aeneas Aeneas.Std
namespace rind.spec

theorem sha384C_eq (m : List U8) : sha2.sha384C (m.map (·.bv)) = (sha384 m).map (·.bv) := by
  rw [sha2.sha384C_eq, sha384_bv]

theorem sha512C_eq (m : List U8) : sha2.sha512C (m.map (·.bv)) = (sha512 m).map (·.bv) := by
  rw [sha2.sha512C_eq, sha512_bv]

end rind.spec
