module
public import Rind.X86_64.Types

-- quote: rind/src/low/x86_64/chacha20.rs|struct VgState(

@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace rind.x86_64.chacha20

/-- The token proving the CPU has SSE4.1. -/
opaque low.x86_64.cpu.HaveSse41 : Type

/-- The token proving pyca/verified-garbage's AVX-512 IFMA ChaCha20-Poly1305
runs here. -/
opaque low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305 : Type

/-- The token proving pyca/verified-garbage's AVX-512 IFMA Poly1305 update
runs here. -/
opaque low.x86_64.cpu.HaveIfmaForVgPoly1305 : Type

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
@[reducible] def low.x86_64.chacha20.VgState : Type := Std.Array Std.U8 768#usize

end rind.x86_64.chacha20
