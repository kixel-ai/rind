module
public import Rind.X86_64.Rsa.AssemblyExternal
@[expose] public section

/-! The functions the x86_64 RSA translation leaves opaque, which it reaches
as the target's translation, `Rind.X86_64.FunsExternal`, and
`Rind.X86_64.Rsa.AssemblyExternal` define them, in the namespace above its
own: hashes, random sources, constant-time compare and wipes, DER decoding,
and the Montgomery and assembly routines. -/
