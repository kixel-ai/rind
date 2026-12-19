module

public import VerifiedGarbage.Impl.Ecdsa.Verify.AArch64
public import VerifiedGarbage.Impl.Weierstrass.Rcb0
public import VerifiedGarbage.Impl.Weierstrass.AArch64.TCombGeneral
public import VerifiedGarbage.Spec.Secp256k1
public import VerifiedGarbage.Spec.BrainpoolP224r1
public import VerifiedGarbage.Spec.BrainpoolP256r1
public import VerifiedGarbage.Spec.BrainpoolP384r1
public import VerifiedGarbage.Spec.BrainpoolP512r1
public import VerifiedGarbage.Spec.P192

/-! General complete addition for the public joint verification loops, which
share this large kernel across table setup, both doublings and the addition,
and for the signature's fixed-base comb. -/

@[expose] public section
namespace VG.Impl.Ecdsa.Verify.AArch64.GeneralSum
open VG VG.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64

/-- General complete addition uses `a` and `3b`. -/
def slots (c : Ecdsa.AArch64.Cfg) : RcbSlots := { c.rcbSlots with b3 := c.sl EXPP }

/-- The addition's formula: Algorithm 7 of Renes, Costello and Batina for `a = 0`, else
Algorithm 1. -/
def formula (c : Ecdsa.AArch64.Cfg) : List FOp :=
  if c.C.a = 0 then rcb0 (slots c) (c.pt RX RY RZ) (c.pt TX TY TZ) (c.pt DX DY DZ)
  else rcb (slots c) (c.pt RX RY RZ) (c.pt TX TY TZ) (c.pt DX DY DZ)

/-- `R = R + T`, through `D`. The field operations preserve the link, and
products of four words are calls, the link in the lane above those its callers keep theirs in. -/
def inlineSum (c : Ecdsa.AArch64.Cfg) : Prog isa :=
  .seq (match Mont.regsName c.n c.C.p with
    | some f => fprogL (some f) c.MP' (formula c) .v31 1
    | none => fprogB c.MP' (formula c) true)
    (.block (copy c.n (c.sl RX) (c.sl DX) ++
      (copy c.n (c.sl RY) (c.sl DY) ++ copy c.n (c.sl RZ) (c.sl DZ))))

/-- The measured kernels large enough to share across the public loop. -/
def sharedName (c : Ecdsa.AArch64.Cfg) : Option String :=
  if c.n = 5 then some "vg_brainpoolp320r1_verify_add"
  else if c.C.p = Spec.Secp256k1.p then some "vg_secp256k1_verify_add"
  else if c.C.p = Spec.BrainpoolP256r1.p then some "vg_brainpoolp256r1_verify_add"
  else if c.C.p = Spec.BrainpoolP224r1.p then some "vg_brainpoolp224r1_verify_add"
  else if c.C.p = Spec.BrainpoolP384r1.p then some "vg_brainpoolp384r1_verify_add"
  else if c.C.p = Spec.BrainpoolP512r1.p then some "vg_brainpoolp512r1_verify_add"
  else if c.C.p = Spec.P192.p then some "vg_p192_verify_add"
  else none

/-- Share the selected kernels across table setup and the joint loop. -/
def sum (c : Ecdsa.AArch64.Cfg) : Prog isa :=
  match sharedName c with
  | some name => .call name (inlineSum c)
  | none => inlineSum c

/-- The signature's comb, its negation scratch where `sum` reads `3b`. -/
def combCfg (c : Ecdsa.AArch64.Cfg) : TCombCfg := { c.combCfg with neg := c.sl EXPP }

/-- `[k]G` by the fixed-base comb, its additions `sum`. -/
def comb (c : Ecdsa.AArch64.Cfg) : Prog isa :=
  TCombCfg.generalComb (combCfg c) (c.mont (3 * c.C.b)) (sum c)

end VG.Impl.Ecdsa.Verify.AArch64.GeneralSum
