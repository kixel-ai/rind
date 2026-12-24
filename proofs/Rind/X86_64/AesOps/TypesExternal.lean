module
public import Rind.X86_64.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace rind.x86_64

/-- The token proving the CPU has VAES and AVX2 for pyca/verified-garbage's
AES-CTR. -/
opaque low.x86_64.cpu.HaveVaesForVgAesCtr : Type

/-- The token proving the CPU has VAES and AVX2 for rind's AES-CBC decryption. -/
opaque low.x86_64.cpu.HaveVaesForAesCbc : Type

/-- The token proving the CPU has AES-NI, PCLMULQDQ, SSSE3, and SSE4.1. -/
opaque low.x86_64.cpu.HaveAesHardware : Type

/-- The token proving the CPU has AVX and MOVBE besides `HaveAesHardware`'s,
which Vale's AES-GCM needs. It holds nothing, and Lean can make one freely, so
no theorem may read a CPU feature off it: Rust's private field limits who can.
`admin/prove` fails unless this quote is still the type:

```rust
pub(crate) struct HaveAvxMovbeForAesGcm(());

```
-/
structure low.x86_64.cpu.HaveAvxMovbeForAesGcm where

/-- The token proving the CPU has VAES and VPCLMULQDQ for AES-GCM. -/
opaque low.x86_64.cpu.HaveVaesAvx2ForAesGcm : Type

/-- The token proving the CPU has AVX-512 for AES-GCM. -/
opaque low.x86_64.cpu.HaveAvx512ForAesGcm : Type

/-- The AVX-512 feature token for pyca/verified-garbage's AES-GCM. -/
opaque low.x86_64.cpu.HaveAvx512ForVgAesGcm : Type

/-- pyca/verified-garbage's AES-GCM key context. -/
structure low.x86_64.aes_gcm_vg.VgKey where
  ctx : BitVec 64 → BitVec 8
  rounds : Nat

/-- The cell for pyca/verified-garbage's AES-GCM key context, which a key on
Zen 5 makes on its first long message. A null pointer is `none`. The model
cannot see `get` fill the cell through `&self`.
`admin/prove` fails unless this quote is still the type:

```rust
pub(crate) struct LazyVgKey {
    ctx: AtomicPtr<VgKey>,
    token: HaveAvx512ForVgAesGcm,
}

```
-/
structure low.x86_64.aes_gcm_vg.LazyVgKey where
  ctx : Option low.x86_64.aes_gcm_vg.VgKey
  token : low.x86_64.cpu.HaveAvx512ForVgAesGcm

end rind.x86_64
