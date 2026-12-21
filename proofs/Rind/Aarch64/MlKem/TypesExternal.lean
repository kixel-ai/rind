module
public import Rind.Aarch64.Types
@[expose] public section
set_option linter.dupNamespace false

/-! The types the aarch64 ML-KEM translation, `Rind.Aarch64.MlKem.Funs`, leaves
opaque: the SHA-3 sponges, the entry guard, and ASN.1's error come from the
target's translation above; the empty `mlkem768_vg.KeyPair` token lives here. -/

namespace rind.aarch64

/-- The token proving pyca/verified-garbage's ML-KEM-768 key generation and
decapsulation run here, which they never do on aarch64: an empty enum. -/
@[reducible] def low.generic.mlkem768_vg.KeyPair : Type := Empty

end rind.aarch64
