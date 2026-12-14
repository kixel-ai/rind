module
public import Rind.X86_64.Funs
public import Rind.X86_64.Nist.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-!
The functions the x86_64 NIST curve and ECDSA translation,
`Rind.X86_64.Nist.Funs`, leaves opaque beyond those the target's translation
and `Rind.X86_64.FunsExternal` define, in the namespace above its own, where
they keep the target's names: key generation through a `dyn RandomSource`. `admin/prove` writes the aarch64 copy by renaming the target.
-/

namespace rind.x86_64

open rind.x86_64.nist

/-- P-256's ECDSA key generation, which the signing theorems model. -/
opaque high.curve.P256.Insts.RindHighCurveCurveStaticPrivateKeyVerifyingKeyScalar.generate_random_key
  {T0 : Type _} (midrngRandomSourceInst : mid.rng.RandomSource T0) :
  T0 → Result ((core.result.Result mid.p256.StaticPrivateKey error.Error) × T0)

/-- P-384's ECDSA key generation, which the signing theorems model. -/
opaque high.curve.P384.Insts.RindHighCurveCurveStaticPrivateKeyVerifyingKeyScalar.generate_random_key
  {T0 : Type _} (midrngRandomSourceInst : mid.rng.RandomSource T0) :
  T0 → Result ((core.result.Result mid.p384.StaticPrivateKey error.Error) × T0)

/-- P-521's ECDSA key generation, which the signing theorems model. -/
opaque high.curve.P521.Insts.RindHighCurveCurveStaticPrivateKeyVerifyingKeyScalar.generate_random_key
  {T0 : Type _} (midrngRandomSourceInst : mid.rng.RandomSource T0) :
  T0 → Result ((core.result.Result mid.p521.StaticPrivateKey error.Error) × T0)

opaque mid.p256.PrivateKey.new_random
  : Result (core.result.Result mid.p256.PrivateKey error.Error)

opaque mid.p521.PrivateKey.new_random
  : Result (core.result.Result mid.p521.PrivateKey error.Error)

opaque mid.p384.PrivateKey.new_random
  : Result (core.result.Result mid.p384.PrivateKey error.Error)

opaque mid.p521.Scalar.random : Result (core.result.Result mid.p521.Scalar error.Error)

end rind.x86_64
