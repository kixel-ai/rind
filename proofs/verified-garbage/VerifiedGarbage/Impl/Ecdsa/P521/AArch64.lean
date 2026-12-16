module

public import VerifiedGarbage.Impl.Ecdsa.AArch64
public import VerifiedGarbage.Impl.Ecdsa.AArch64.CombCall
public import VerifiedGarbage.Impl.P521.CombTable75
public import VerifiedGarbage.Impl.Fe58.AArch64.P521Comb
public import VerifiedGarbage.Impl.Mont.AArch64.P521

/-! # ECDSA over P-521 on AArch64: nine-word field elements and scalars -/

@[expose] public section

namespace VG.Impl.Ecdsa.AArch64

open VG.AArch64 VG.Impl.Mont VG.Impl.Mont.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64
open VG.Impl.Fe58.AArch64.Area (at_ near)

/-- P-521 as the code has it. -/
def p521 : Cfg := ⟨9, Spec.P521.curve, Impl.P521.p521Comb75, Impl.P521.p521Comb75Start, "VG_P521_COMB", true,
  some Impl.Weierstrass.Inverse.p521, none⟩

/-- `[k]G` for `k` from 1 to `n - 1`, in 58-bit limbs in the second half of the working space
(`Impl/Fe58/AArch64/P521Comb.lean`). -/
def Cfg.comb58 (c : Cfg) : Prog isa :=
  .seq (.block (copy 9 (at_ 18) (c.sl K) ++ copy 9 (at_ 19) (c.sl MN))) <|
  .seq (near Fe58.AArch64.Comb.mult) <|
  .block (Mont.AArch64.P521.add (c.sl RX) (at_ 22) (at_ 23) ++
    (Mont.AArch64.P521.add (c.sl RY) (at_ 24) (at_ 25) ++ Mont.AArch64.P521.add (c.sl RZ) (at_ 26) (at_ 27)))

/-- The body of `vg_p521_comb`, which signatures and public keys call. -/
def combP521 : Prog isa := p521.comb58

/-- `[k]G`, by a call of `vg_p521_comb`: `x30` kept in lane 0 of `v27`, which the comb does not write. -/
def gMulP521 : Prog isa := combCall "vg_p521_comb" (.vec .v27) combP521

/-- `vg_ecdsa_p521_sign`. -/
def signP521 : Prog isa := p521.signWith gMulP521

end VG.Impl.Ecdsa.AArch64
