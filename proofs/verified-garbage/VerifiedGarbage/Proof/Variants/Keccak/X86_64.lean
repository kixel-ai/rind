module

public import VerifiedGarbage.Proof.Sha3.X86_64.Scrub
public import VerifiedGarbage.Proof.Variants.Keccak.X86_64.Avx512

/-! # The implementations of `Keccak` on x86-64 -/

@[expose] public section

namespace VG.Proof.Variants.Keccak.X86_64

def scalar : Proof.Sha3.X86_64.Scrub.Variant := Proof.Sha3.X86_64.Scrub.Variant.scalar

def avx512 : Proof.Sha3.X86_64.Scrub.Variant := Proof.Variants.Keccak.X86_64.Avx512.variant

/-- Every implementation, best first: each function generic over them is
emitted with each (the registration files that import this), and its
dispatcher tries them in this order. -/
def variants := [avx512, scalar]

end VG.Proof.Variants.Keccak.X86_64
