module

public import VerifiedGarbage.Impl.Ecdsa.P256.AArch64
public import VerifiedGarbage.Impl.Weierstrass.AArch64.Forward

@[expose] public section

namespace VG.Impl.P256.VerifyDouble
open VG VG.AArch64 VG.Impl.Mont VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64
open VG.Impl.Ecdsa.AArch64

deriving instance DecidableEq for VG.Impl.Mont.Mod, RcbSlots, Pt

def M := p256.MP'
def S := p256.rcbSlots
def R := p256.pt RX RY RZ
def D := p256.pt DX DY DZ
def E := p256.pt TX TY TZ

/-- The doubling of the exceptional additions, which a verification rarely runs: P-256's products
are calls. -/
def double (m : Mod) (slots : RcbSlots) (p o : Pt) : Prog isa :=
  fprogL (if m = M then Mont.regsName M.n p256.C.p else none) m (dblJMul slots p o)

end VG.Impl.P256.VerifyDouble
