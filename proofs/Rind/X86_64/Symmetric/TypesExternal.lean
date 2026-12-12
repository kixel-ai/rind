module
public import Rind.X86_64.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-! The rind types the x86_64 symmetric cipher and AEAD translation
(`Rind.X86_64.Symmetric.Funs`) leaves opaque, beyond the target's shared ones
in `Rind.X86_64.Types`. -/

namespace rind.x86_64.symmetric

/-- The token proving the CPU has SSE4.1. -/
opaque low.x86_64.cpu.HaveSse41 : Type

/-- The token proving pyca/verified-garbage's AVX-512 IFMA ChaCha20-Poly1305
runs here. -/
opaque low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305 : Type

/-- The token proving the CPU has AES-NI, PCLMULQDQ, SSSE3, and SSE4.1. -/
opaque low.x86_64.cpu.HaveAesHardware : Type

/-- The token proving the CPU has AVX and MOVBE besides `HaveAesHardware`'s,
which Vale's AES-GCM needs. -/
opaque low.x86_64.cpu.HaveAvxMovbeForAesGcm : Type

/-- The token proving the CPU has VAES and VPCLMULQDQ for AES-GCM. -/
opaque low.x86_64.cpu.HaveVaesAvx2ForAesGcm : Type

/-- The token proving the CPU has AVX-512 for AES-GCM. -/
opaque low.x86_64.cpu.HaveAvx512ForAesGcm : Type

/-- The AVX-512 feature token for pyca/verified-garbage's AES-GCM. -/
opaque low.x86_64.cpu.HaveAvx512ForVgAesGcm : Type

/-- The token proving the CPU has VAES and AVX2 for pyca/verified-garbage's
AES-CTR. -/
opaque low.x86_64.cpu.HaveVaesForVgAesCtr : Type

/-- The token proving the CPU has VAES and AVX2 for rind's AES-CBC decryption. -/
opaque low.x86_64.cpu.HaveVaesForAesCbc : Type

/-- The AES keys and GHASH tables of the tiers no proof covers. -/
opaque low.x86_64.vpaes_x86_64.VpaesKey : Type
opaque low.x86_64.vpaes_x86_64.VpaesDecKey : Type
opaque low.x86_64.aes_nohw.NohwKey : Type
opaque low.x86_64.ghash_ssse3_x86_64.Ssse3Table : Type
opaque low.x86_64.ghash_nohw.NohwTable : Type

inductive low.x86_64.aes_gcm_vaes.Width where
  | Avx2 (token : low.x86_64.cpu.HaveVaesAvx2ForAesGcm)
  | Avx512 (token : low.x86_64.cpu.HaveAvx512ForAesGcm)

/-- The 16 consecutive blocks of the assembly table and its CPU token. -/
structure low.x86_64.aes_gcm_vaes.VaesKernel where
  htable : Fin 16 → BitVec 128
  width : low.x86_64.aes_gcm_vaes.Width

/-- pyca/verified-garbage's AES-GCM key context, which a key on Zen 5 makes on
its first long message, and the cell that holds it. -/
opaque low.x86_64.aes_gcm_vg.LazyVgKey : Type
structure low.x86_64.aes_gcm_vg.VgKey where
  ctx : BitVec 64 → BitVec 8
  rounds : Nat

/-- A header-protection key with its cipher's mask, as `Rind.X86_64.QuicDispatch` models it:
the key, since `Masker::new` builds every one with `C`'s own `mask`, which the
model calls directly. -/
@[reducible] def aead.quic.Masker (C : Type) : Type := C

/-- An expanded AEAD key with its cipher's functions, as `Rind.X86_64.AeadDispatch`
models it: the key, since `Expanded::expand` builds every one with `C`'s own
`seal` and `open`, which the model calls directly. -/
@[reducible] def aead.Expanded (C : Type) : Type := C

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

end rind.x86_64.symmetric
