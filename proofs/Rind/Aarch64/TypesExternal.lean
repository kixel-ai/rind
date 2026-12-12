module
public import Aeneas
public import Rind.Core
public import Rind.ReuseCache
-- `FunsExternal` defines `der_to_fixed` as `Rind.Der`'s. Imported here, before
-- this translation's types, since `@[discriminant]` names its instances
-- outside any namespace, by the type's last component, and Lean numbers a
-- name an import already holds, but not one two imports both define.
public import Rind.Der.Funs
public import Rind.Aarch64.DigestAlgorithm
public import Rind.Aarch64.Neon
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-! The rind types the aarch64 translation leaves opaque.
`Rind.Aarch64.DigestDispatch` models `high.digest.Ops`,
`Rind.Aarch64.DigestAlgorithm` `Algorithm` and `Digest`, and
`Rind.Aarch64.Neon` the vector types. -/

namespace rind.aarch64

/-- The entry guard every operation holds, which changes no value. -/
opaque low.entry.Entry : Type

/-- The guard that keeps the CPU's data-independent timing mode on, which
changes no value. -/
opaque low.mcdt.Mcdt : Type

/-- The token proving the CPU has the SHA-512 instructions. -/
opaque low.aarch64.cpu.HaveSha3 : Type

/-- The token proving the CPU has the crypto extension's instructions, SHA-256's
among them. -/
opaque low.aarch64.cpu.HaveCryptoExt : Type

/-- A value its owner builds once and keeps, whose atomics Aeneas cannot
translate: `Rind.ReuseCache`'s quoted model. -/
abbrev low.generic.reuse_cache.ReuseCache := rind.reuseCache.ReuseCache

/-- MD5's chaining state, which no proof covers. -/
opaque mid.md5.Md5State : Type

/-- An MD5 context, which no proof covers. -/
opaque mid.md5.Md5Context : Type

/-- A `&'static T` that a wiped value may hold, as `Rind.Aarch64.Dispatch` models it:
the `T`, since only the drop that wipes it leaves it `None`. -/
@[reducible] def low.generic.zeroise.ZeroableRef (T : Type) : Type := T

/-- A hash's context functions, as `Rind.Aarch64.DigestDispatch` models them:
nothing, since `Hashing::start` builds the only one, of `C`'s own
`HashContext` functions, which the model calls directly. -/
@[reducible] def high.digest.Ops (_C : Type) : Type := Unit

end rind.aarch64
