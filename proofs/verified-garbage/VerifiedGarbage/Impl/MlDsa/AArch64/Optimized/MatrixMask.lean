module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Call

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.Optimized.MatrixMask
open VG VG.AArch64 VG.Impl.MlDsa.AArch64.Call

def group (i : Nat) : List Instr :=
  [.ldrq .v1 .x1 (16*i),.vop (.logic .and .v1 .v1 .v0),.strq .v1 .x1 (16*i)]

def advance : List Instr := [.addImm .x .x1 .x1 64,.subImm .x .x2 .x2 1]

def body : List Instr := (List.range 4).flatMap group ++ advance

/-- The four-vector cleanup of `64 x2` bytes at `x1` by the result `w0`, which the
functions that sample polynomials share; all addresses and loop counts are public. -/
def leaf : Prog isa :=
  .seq (.block [.movz .x .x8 0 0,.sub .w .x8 .x8 .x0,.vop (.dup .s4 .v0 .x8)])
    (.loop (.block body) (.nonzero .x .x2))

/-- The `count` coefficients at `a` masked by the result `w0` (0 or 1) of the sampler that
wrote them: unchanged if 1, and zero if 0, so that they are reduced either way, without a
branch. -/
def code (a : Ptr) (count : Nat) : Prog isa :=
  .seq (.block (lea .x1 a.1 a.2 ++ ([.movz .x .x2 (BitVec.ofNat 16 (count/16)) 0] : List Instr)))
    (.call "vg_mldsa_mask_polys" leaf)

end VG.Impl.MlDsa.AArch64.Optimized.MatrixMask
