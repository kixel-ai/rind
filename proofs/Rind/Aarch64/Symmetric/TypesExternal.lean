module
public import Rind.Aarch64.Types
public import Rind.Vale
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-! The rind types the aarch64 symmetric cipher and AEAD translation
(`Rind.Aarch64.Symmetric.Funs`) leaves opaque, beyond the target's shared ones
in `Rind.Aarch64.Types`. -/

namespace rind.aarch64.symmetric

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

/-- A header-protection key with its cipher's mask, as `Rind.Aarch64.QuicDispatch` models it:
the key, since `Masker::new` builds every one with `C`'s own `mask`, which the
model calls directly. -/
@[reducible] def aead.quic.Masker (C : Type) : Type := C

/-- An expanded AEAD key with its cipher's functions, as `Rind.Aarch64.AeadDispatch`
models it: the key, since `Expanded::expand` builds every one with `C`'s own
`seal` and `open`, which the model calls directly. -/
@[reducible] def aead.Expanded (C : Type) : Type := C

end rind.aarch64.symmetric
