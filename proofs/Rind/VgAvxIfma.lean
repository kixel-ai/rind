module
public import AvxIfma.Exchange
public import Rind.VgAudit
public import Rind.VgAudit.Artifacts.X25519.X86_64

/-! The VEX printer consumes a separate list, whose exchange replaces the
ladder. -/

namespace rind.vg.x86_64
open VG

public def vexExchange : Source X86_64.target AvxIfma.vexRoutines "vg_x25519_exchange_ifma" :=
  ofVerified (AvxIfma.exchange_verified vg_x25519_exchange_ifma.artifact.verified.verified) rfl

/-- info: 'rind.vg.x86_64.vexExchange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vexExchange

end rind.vg.x86_64
