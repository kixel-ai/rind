module
public import Rind.X86_64.AesOps.Types

-- quote: rind/src/low/x86_64/cpu.rs|impl HaveVaesForAes {

@[expose] public section

open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace rind.x86_64

/-!
The VAES dispatch check returns one of two options based on the CPU
features. The option is opaque. Each proof handles both results.

```rust
impl HaveVaesForAes {
    pub(crate) fn check() -> Option<Self> {
        has(AVX | SSSE3 | AES | AVX2 | VAES).then_some(Self(()))
    }
}

```
-/

opaque aesVaesCpu : Option low.x86_64.cpu.HaveVaesForAes

/-- The feature check gives a token exactly when its features are available. -/
def low.x86_64.cpu.HaveVaesForAes.check : Result (Option low.x86_64.cpu.HaveVaesForAes) :=
  ok aesVaesCpu

end rind.x86_64
