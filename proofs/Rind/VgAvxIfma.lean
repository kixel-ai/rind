module
public import AvxIfma.Exchange
public import Rind.VgAudit
public import Rind.VgAudit.Artifacts.X25519.X86_64
public import Rind.VgAudit.Artifacts.Ed25519.X86_64

import all VerifiedGarbage.Artifacts.X25519.X86_64
import all VerifiedGarbage.Artifacts.Ed25519.X86_64

/-! The VEX printer consumes a separate list. Exchange replaces the ladder,
whereas verification only changes the encoding of the IFMA instructions. -/

namespace rind.vg.x86_64
open VG

public def vexExchange : Source X86_64.target AvxIfma.vexRoutines "vg_x25519_exchange_ifma" :=
  ofVerified (AvxIfma.exchange_verified vg_x25519_exchange_ifma.artifact.verified.verified) rfl

public def vexVerify : Source X86_64.target AvxIfma.vexRoutines "vg_ed25519_verify_avx2_ifma" :=
  ofVerified vg_ed25519_verify_avx2_ifma.artifact.verified.verified rfl

/-- info: 'rind.vg.x86_64.vexExchange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vexExchange

/-- info: 'rind.vg.x86_64.vexVerify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vexVerify

end rind.vg.x86_64
