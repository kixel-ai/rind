module
public import Rind.Aarch64.Types
public import Rind.Vale
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace rind.aarch64.aes

/-- The NEON AES keys aarch64 CPUs without the crypto extension run. -/
structure low.aarch64.vpaes_armv8.Key (inverse : Bool) where
  alg : rind.vale.Algorithm
  kw : List (BitVec 32)

abbrev low.aarch64.vpaes_armv8.VpaesKey := low.aarch64.vpaes_armv8.Key false
abbrev low.aarch64.vpaes_armv8.VpaesDecKey := low.aarch64.vpaes_armv8.Key true

/-- pyca/verified-garbage's AES-192-GCM key context, which a key makes on its
first long message on a core without SHA-3. -/
opaque low.aarch64.aes_gcm_vg.VgKey : Type

/-- The cell's initial state. A null pointer is `none`; only the opaque
`get` and clone operations observe a context installed through `&self`.

```rust
pub(crate) struct LazyVgKey {
    ctx: AtomicPtr<VgKey>,
    token: HaveCryptoExt,
}

```
-/
structure low.aarch64.aes_gcm_vg.LazyVgKey where
  ctx : Option low.aarch64.aes_gcm_vg.VgKey
  token : low.aarch64.cpu.HaveCryptoExt

/-- aws-lc's NEON GHASH table, which aarch64 CPUs without the crypto extension run. -/
abbrev low.aarch64.ghash_neon_armv8.NeonTable := BitVec 128

end rind.aarch64.aes
