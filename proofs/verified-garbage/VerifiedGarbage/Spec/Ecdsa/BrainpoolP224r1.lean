module

public import VerifiedGarbage.Spec.Ecdsa.Generic
public import VerifiedGarbage.Spec.BrainpoolP224r1

/-!
# ECDSA over brainpoolP224r1: its instance

**Trusted** (as every file in `Spec/`). The `Instance` of brainpoolP224r1
(`Spec/BrainpoolP224r1.lean`), for the functions of the module `ecdsa_brainpoolp224r1`.
-/

@[expose] public section

namespace VG.Spec.Ecdsa.BrainpoolP224r1

/-- brainpoolP224r1. -/
def inst : Instance where
  curve := Spec.BrainpoolP224r1.curve
  name := "brainpoolp224r1"
  title := "brainpoolP224r1"

end VG.Spec.Ecdsa.BrainpoolP224r1
