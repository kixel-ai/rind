module
public import Rind.X86_64.Funs
public import Rind.X86_64.SlhDsa.Types
@[expose] public section
open Aeneas Aeneas.Std Result rind.x86_64.slhdsa
set_option linter.dupNamespace false

namespace rind.x86_64

/-- Whether SLH-DSA's SHAKE256 hashes eight lanes at once, a check of the
CPU that reads no input, modelled by hand, since the translation leaves
`crate::low` opaque. `admin/prove` fails unless this quote is still that
Rust:

```rust
pub(crate) fn sha3_keccak8x_available() -> bool {
    #[cfg(rind_backend = "x86_64")]
    return super::super::x86_64::cpu::HaveAvx512Vl::check().is_some();
    #[cfg(not(rind_backend = "x86_64"))]
    false
}

```
-/
def low.generic.keccak4x.sha3_keccak8x_available : Result Bool := do
  let vl ← low.x86_64.cpu.HaveAvx512Vl.check
  ok vl.isSome

end rind.x86_64
