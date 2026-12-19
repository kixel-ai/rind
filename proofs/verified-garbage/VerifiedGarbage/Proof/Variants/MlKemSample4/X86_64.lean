module

public import VerifiedGarbage.Proof.MlKem.X86_64.Sample4Impl
public import VerifiedGarbage.Proof.Variants.Keccak.X86_64
public import VerifiedGarbage.TCB.Registration

/-! # The implementations of `MlKemSample4` on x86-64 -/

@[expose] public section

namespace VG.Proof.Variants.MlKemSample4.X86_64

def avx2 : Proof.MlKem.X86_64.Sample4Impl := .avx2

def avx512 : Proof.MlKem.X86_64.Sample4Impl := .avx512

def vbmi2 : Proof.MlKem.X86_64.Sample4Impl := .vbmi2

def scalar : Proof.MlKem.X86_64.Sample4Impl := .scalar

/-- `v` with the first permutation of `Keccak`'s list whose CPU features it
needs too (`Sample4Impl.features`): its callers then need no CPU feature
that `v`'s own do not. -/
def withKeccak (v : Proof.MlKem.X86_64.Sample4Impl) : Proof.MlKem.X86_64.Sample4Impl :=
  match Keccak.X86_64.variants.find? fun K =>
      (Code.requiresDedup X86_64.isa K.callee.code fun _ => false).all v.features.contains with
  | some K => v.withKeccak K.toPermutation K.side
  | none => v

/-- Every implementation, best first: each function generic over them is
emitted with each (the registration files that import this), and its
dispatcher tries them in this order. -/
def variants := [vbmi2, avx512, avx2, scalar].map withKeccak

end VG.Proof.Variants.MlKemSample4.X86_64
