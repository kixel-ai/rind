module
public import Rind.Aarch64.Funs
public import Rind.Aarch64.SlhDsa.Types
@[expose] public section
open Aeneas Aeneas.Std Result rind.aarch64.slhdsa
set_option linter.dupNamespace false

namespace rind.aarch64

/-- Whether SLH-DSA's SHAKE256 hashes eight lanes at once: always false off
x86_64. `admin/prove` fails unless this quote is still that Rust:

```rust
pub(crate) fn sha3_keccak8x_available() -> bool {
    #[cfg(rind_backend = "x86_64")]
    return super::super::x86_64::cpu::HaveAvx512Vl::check().is_some();
    #[cfg(not(rind_backend = "x86_64"))]
    false
}

```
-/
def low.generic.keccak4x.sha3_keccak8x_available : Result Bool := ok false

end rind.aarch64
