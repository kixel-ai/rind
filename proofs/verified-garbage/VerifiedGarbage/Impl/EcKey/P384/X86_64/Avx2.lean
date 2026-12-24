module

public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.EcKey.P384.X86_64
public import VerifiedGarbage.Impl.Ecdsa.P384.X86_64.Avx2

/-! # P-384 public keys on x86-64 with AVX2: `[d]G` in vectors -/

@[expose] public section

namespace VG.Impl.EcKey.X86_64

open VG.X86_64 VG.Impl.Ecdsa.X86_64

/-- `vg_ec_p384_public_key_avx2`. -/
def publicKeyP384Avx2 : Prog isa := Cfg.publicKeyBy p384x callMulBaseP384Avx2 (Cfg.middle p384x)

end VG.Impl.EcKey.X86_64

namespace VG.Impl.EcKey.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (scrubAll)

/-- `vg_ec_p384_public_key_avx2` as emitted: its code, then its cleanup. -/
def publicKeyP384Avx2 : Prog isa := scrubAll .avx 32 16 _root_.VG.Impl.EcKey.X86_64.publicKeyP384Avx2

end VG.Impl.EcKey.X86_64.Fn
