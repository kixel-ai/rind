module
public import Rind.Exec.Fips512
public import Rind.Exec.S2nSha512
@[expose] public section

namespace rind.spec.s2n.sha512

/-- `compressRounds`, reading word `n` of the schedule `W`. -/
def compressRoundsC (W hsh : List (BitVec 64)) : Nat → List (BitVec 64)
  | 0 => hsh
  | n + 1 => round (compressRoundsC W hsh n) constants[n]! W[n]!

/-- `block`, over `compressRoundsC` and `Rind.Sha2`'s schedule. -/
def blockC (m hsh : List (BitVec 64)) : List (BitVec 64) :=
  let res := compressRoundsC (fips512.schedule m) hsh 80
  [res[0]! + hsh[0]!, res[1]! + hsh[1]!, res[2]! + hsh[2]!, res[3]! + hsh[3]!,
   res[4]! + hsh[4]!, res[5]! + hsh[5]!, res[6]! + hsh[6]!, res[7]! + hsh[7]!]

/-- `hashBlocks`, over `blockC`. -/
def hashBlocksC (m : Nat → List (BitVec 64)) (hsh : List (BitVec 64)) : Nat → List (BitVec 64)
  | 0 => hsh
  | n + 1 => blockC (m n) (hashBlocksC m hsh n)

end rind.spec.s2n.sha512
