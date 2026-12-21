module
public import Rind.Aarch64.Generated.VgLinked
@[expose] public section

namespace rind.aarch64

/-- The modulus and Montgomery R² as little-endian limbs, or rejection. -/
def rsaPrecompute (bs : List (BitVec 8)) : Option (List (BitVec 64)) :=
  let n := bs.foldl (fun x b => 256 * x + b.toNat) 0
  let w := (bs.length + 7) / 8
  let limbs := fun (x : Nat) => (List.range w).map fun i => BitVec.ofNat 64 (x / 2 ^ (64 * i))
  if n % 2 == 1 && 2 ^ 511 ≤ n && n < 2 ^ 8192 && 256 ^ (bs.length - 1) ≤ n then
    some (limbs n ++ limbs (2 ^ (128 * w) % n))
  else none

def rsaPrecomputePost (s u : VG.AArch64.isa.State) : Prop :=
  let v := (VG.AArch64.abi.ret u).setWidth 32
  let out := rsaWordsAt u.mem (s.gpr .x0) (s.gpr .x1).toNat
  match rsaPrecompute (memoryBytes s.mem (s.gpr .x2) (s.gpr .x3).toNat) with
  | some ws => v = 1 ∧ out = ws
  | none => v = 0 ∧ out = List.replicate (s.gpr .x1).toNat 0

def RsaPrecomputeExec : Prop :=
  ∀ s, rsaPrecomputeInputs.pre s → ∃ tr u,
    VG.Exec VG.AArch64.isa rsaPrecomputeCode s tr u ∧ VG.AArch64.abiPreserved s u ∧
    rsaPrecomputePost s u

end rind.aarch64
