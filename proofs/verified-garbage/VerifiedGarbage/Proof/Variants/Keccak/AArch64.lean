module

public import VerifiedGarbage.Proof.Sha3.AArch64.Scalar.Backend
public import VerifiedGarbage.Proof.Sha3.AArch64.Sha3.Backend

/-! # The implementations of `Keccak` on AArch64 -/

@[expose] public section

namespace VG.Proof.Variants.Keccak.AArch64

def scalar : Proof.Sha3.AArch64.Permutation := Proof.Sha3.AArch64.Scalar.backend

-- FEAT_SHA3's Keccak is faster on Apple's cores, and slower on Neoverse N2.
def sha3 : Proof.Sha3.AArch64.Permutation :=
  { Proof.Sha3.AArch64.Sha3.Vector.backend with vendor := some "apple" }

/-- Every implementation, best first: each function generic over them is
emitted with each (the registration files that import this), and its
dispatcher tries them in this order. -/
def variants := [sha3, scalar]

/-- FEAT_SHA3 for paired states, general registers for single ones. -/
def pairs : Proof.Sha3.AArch64.Permutation := Proof.Sha3.AArch64.Scalar.pairs

/-- The implementations for functions that permute paired states too. -/
def pairedVariants := [sha3, pairs, scalar]

end VG.Proof.Variants.Keccak.AArch64
