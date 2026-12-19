module

public import VerifiedGarbage.Impl.P256.EcdhJac
public import VerifiedGarbage.Impl.P256.EcdhJac.Frontend
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Impl.P256.EcdhJac
meta import VerifiedGarbage.Impl.P256.EcdhJac.Frontend
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit

@[expose] public section

namespace VG.Proof.P256.EcdhJac
open VG VG.AArch64

def before : Prog isa := Impl.P256.EcdhJac.Frontend.before Impl.Ecdsa.AArch64.p256
def mq : Prog isa := .seq Impl.P256.EcdhJac.prep Impl.P256.EcdhJac.wrappedWindow
def multiply : Prog isa := .seq mq Impl.Ecdsa.AArch64.p256.pPow
def finish : Prog isa := Impl.Ecdh.AArch64.Cfg.middle Impl.Ecdsa.AArch64.p256
end VG.Proof.P256.EcdhJac
namespace VG
/-! The window (its doublings woven with the table's scan, its additions
through the forwarding pass) is in both `exchange` and `multiply`: it has a
literal of its own first, which those two read, so that the kernel runs the
passes once. -/
materialize_code Impl.P256.EcdhJac.wrappedWindow
materialize_code Impl.P256.EcdhJac.exchange
materialize_code Proof.P256.EcdhJac.before
materialize_code Proof.P256.EcdhJac.multiply
materialize_code Proof.P256.EcdhJac.finish
end VG
