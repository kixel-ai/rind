module
public import Rind.Aarch64.XWingApi
@[expose] public section
open Aeneas Aeneas.Std Result rind.aarch64.mlkem

namespace rind.aarch64.XWingApi

open MlKemApi (params params_set)

/-- VG never generates or decapsulates a key on aarch64. -/
theorem vgKeyPairNone : mid.mlkem.vg_key_pair (params .ML_KEM_768) = ok none := by
  unfold mid.mlkem.vg_key_pair
  simp only [(params_set _).K, bind_ok]
  rfl

end rind.aarch64.XWingApi
