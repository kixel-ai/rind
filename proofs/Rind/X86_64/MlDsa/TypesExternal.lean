module
public import Rind.Core.Basic
public import Rind.X86_64.Types
public import Rind.ReuseCache.Funs
public section

/-! The types the x86_64 ML-DSA translation, `Rind.X86_64.MlDsa.Funs`, leaves
opaque: the SHA-3 sponges, random source, signature buffer, entry guard, and
CPU feature tokens come from the target's translation above, and the
expansion's `ReuseCache` from its own, which every target shares. -/
