module
public import Rind.X86_64.Types
@[expose] public section

/-! The types the x86_64 SLH-DSA translation, `Rind.X86_64.SlhDsa.Funs`, leaves
opaque: the SHA-2 and SHA-3 sponges, random source, entry guard, and CPU
feature tokens come from the target's translation above. -/
