module
public import Aeneas
public import Rind.Core
public import Rind.ReuseCache
-- `FunsExternal` defines `der_to_fixed` as `Rind.Der`'s. Imported here, before
-- this translation's types, since `@[discriminant]` names its instances
-- outside any namespace, by the type's last component, and Lean numbers a
-- name an import already holds, but not one two imports both define.
public import Rind.Der.Funs
public import Rind.X86_64.DigestAlgorithm
public import Rind.X86_64.Simd
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-! The rind types the x86_64 translation leaves opaque. `Rind.X86_64.DigestDispatch`
models `high.digest.Ops`, `Rind.X86_64.DigestAlgorithm` `Algorithm` and
`Digest`, and `Rind.X86_64.Simd` `__m128i`. -/

namespace rind.x86_64

/-- The entry guard every operation holds, which changes no value. -/
opaque low.entry.Entry : Type

/-- The guard that keeps the CPU's data-independent timing mode on, which
changes no value. -/
opaque low.mcdt.Mcdt : Type

/-- The token proving the CPU has BMI2 and ADX. -/
opaque low.x86_64.cpu.HaveBmi2Adx : Type

/-- The tokens proving the CPU has what each SHA-1, SHA-256, and SHA-512
routine needs: the SHA extensions, AVX, AVX2, and SSSE3. -/
opaque low.x86_64.cpu.HaveSha1 : Type
opaque low.x86_64.cpu.HaveSha256 : Type
opaque low.x86_64.cpu.HaveAvx : Type
opaque low.x86_64.cpu.HaveAvx2 : Type
opaque low.x86_64.cpu.HaveSsse3 : Type

/-- MD5's chaining state, which no proof covers. -/
opaque mid.md5.Md5State : Type

/-- A value its owner builds once and keeps, whose atomics Aeneas cannot
translate: `Rind.ReuseCache`'s quoted model. -/
abbrev low.generic.reuse_cache.ReuseCache := rind.reuseCache.ReuseCache

/-- An MD5 context, which no proof covers. -/
opaque mid.md5.Md5Context : Type

/-- A `&'static T` that a wiped value may hold, as `Rind.X86_64.Dispatch` models it:
the `T`, since only the drop that wipes it leaves it `None`. -/
@[reducible] def low.generic.zeroise.ZeroableRef (T : Type) : Type := T

/-- A hash's context functions, as `Rind.X86_64.DigestDispatch` models them:
nothing, since `Hashing::start` builds the only one, of `C`'s own
`HashContext` functions, which the model calls directly. -/
@[reducible] def high.digest.Ops (_C : Type) : Type := Unit

/-- The token proving the CPU has AVX-512 F and VL, with what `HaveAvx2`
proves. -/
opaque low.x86_64.cpu.HaveAvx512Vl : Type

end rind.x86_64
