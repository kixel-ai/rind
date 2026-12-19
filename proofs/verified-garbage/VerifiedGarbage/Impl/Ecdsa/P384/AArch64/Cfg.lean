module

public import VerifiedGarbage.Impl.Ecdsa.AArch64
public import VerifiedGarbage.Impl.P384.CombTable7

/-! # P-384 on AArch64: six-word field elements and scalars, as the code has it -/

@[expose] public section

namespace VG.Impl.Ecdsa.AArch64

open VG.AArch64

/-- `2^-384` modulo P-384's `p`. -/
def p384RInv : Nat := 0x14000000140000000c00000002fffffffcfffffffafffffffbfffffffdffffffebffffffd8ffffffe100000006

/-- The comb's points, their coordinates divided by `R = 2^384`: the table in memory (`Cfg.combWords`), `R` times these, has the
coordinates themselves, as the comb (`Impl/P384/AArch64/Comb.lean`) does not use Montgomery's form. -/
def p384Plain : List (List (Nat × Nat)) :=
  Impl.P384.p384Comb7.map (·.map fun P => (P.1 * p384RInv % Spec.P384.curve.p, P.2 * p384RInv % Spec.P384.curve.p))

/-- P-384 as the code has it. -/
def p384 : Cfg := ⟨6, Spec.P384.curve, p384Plain, Impl.P384.p384Comb7Start, "VG_P384_COMB", true,
  some Impl.Weierstrass.Inverse.p384, none⟩

end VG.Impl.Ecdsa.AArch64
