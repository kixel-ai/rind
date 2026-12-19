module
public import Rind.Aarch64.Rsa.AssemblyExternal
@[expose] public section

/-! The functions the aarch64 RSA translation leaves opaque, which it reaches
as the target's translation, `Rind.Aarch64.FunsExternal`, and
`Rind.Aarch64.Rsa.AssemblyExternal` define them, in the namespace above its
own: hashes, constant-time compare, DER decoding, the Montgomery products,
and pyca/verified-garbage's `R² mod n`. -/
