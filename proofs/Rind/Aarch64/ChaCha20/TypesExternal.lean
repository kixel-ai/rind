module
public import Rind.Aarch64.Types

-- quote: rind/src/low/aarch64/chacha20.rs|struct VgState(

@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace rind.aarch64.chacha20

/-- The token proving the CPU has SVE2, on which ChaCha20-Poly1305's one pass
and `cipher::ChaCha20` run pyca/verified-garbage's routines. -/
opaque low.aarch64.cpu.HaveSve2 : Type

/-- pyca/verified-garbage's ChaCha20 streaming state, as its routines see it:
the 768 bytes of memory they keep it in, all that VG's spec reads of it, as
`Rind.VgChaCha20` proves. Rust leaves it uninitialised: `init` writes the bytes
`apply` reads on entry, and `apply` writes its scratch before reading it, so
the model gives the rest any bytes.
`admin/prove` fails unless this quote is still the type:

```rust
struct VgState(MaybeUninit<[u64; 96]>);

```
-/
@[reducible] def low.aarch64.chacha20.VgState : Type := Std.Array Std.U8 768#usize

end rind.aarch64.chacha20
