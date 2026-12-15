module
public import Rind.Aarch64.Funs
public import Rind.Aarch64.Symmetric.Types
public import Rind.Aarch64.AesGcmModel
public import Rind.Aarch64.ChaCha20NeonModel
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-! The rind functions the aarch64 symmetric cipher and AEAD translation
(`Rind.Aarch64.Symmetric.Funs`) leaves opaque, beside those
`Rind.Aarch64.AesGcmModel`, `Rind.Aarch64.ChaCha20NeonModel`, and
`Rind.Aarch64.Funs` define. -/

namespace rind.aarch64.symmetric

/-! AES-CBC's chained `AESE`, in inline assembly so that its destination is
the chaining register: modelled by hand as `vaeseq_u8` of its operands, the
`AESE` it runs, which `Rind.Aarch64.Neon` models and `admin/neon-vectors.rs`
tests. -/

def low.aarch64.aes_cbc.aese_chained (y b : core.core_arch.arm_shared.neon.uint8x16_t) :
    Result core.core_arch.arm_shared.neon.uint8x16_t :=
  core.core_arch.arm_shared.neon.generated.vaeseq_u8 y b

/-! ChaCha20-Poly1305's one pass: pyca/verified-garbage's SVE2 and NEON
routines, behind one wrapper each, whose contracts
`Rind.Aarch64.VgChaCha20Poly1305` restates, and rind's copy of aws-lc's NEON
routines, whose Lean proofs `Rind.Aarch64.ChaCha20Poly1305` restates. -/

opaque low.aarch64.cpu.HaveSve2.check : Result (Option low.aarch64.cpu.HaveSve2)

opaque low.aarch64.chacha20poly1305.seal_sve2
  : low.aarch64.cpu.HaveSve2 → Std.Array Std.U8 32#usize → Std.Array Std.U8 12#usize →
    Slice Std.U8 → Slice Std.U8 → Result ((Std.Array Std.U8 16#usize) × (Slice Std.U8))

opaque low.aarch64.chacha20poly1305.open_sve2
  : low.aarch64.cpu.HaveSve2 → Std.Array Std.U8 32#usize → Std.Array Std.U8 12#usize →
    Slice Std.U8 → Slice Std.U8 → Std.Array Std.U8 16#usize → Result (Bool × (Slice Std.U8))

opaque low.aarch64.chacha20poly1305.seal_neon
  : Std.Array Std.U8 32#usize → Std.Array Std.U8 12#usize → Slice Std.U8 → Slice Std.U8 →
    Result ((Std.Array Std.U8 16#usize) × (Slice Std.U8))

opaque low.aarch64.chacha20poly1305.open_neon
  : Std.Array Std.U8 32#usize → Std.Array Std.U8 12#usize → Slice Std.U8 → Slice Std.U8 →
    Std.Array Std.U8 16#usize → Result (Bool × (Slice Std.U8))

opaque low.aarch64.chacha20poly1305.seal_aws_lc
  : Std.Array Std.U8 32#usize → Std.Array Std.U8 12#usize → Slice Std.U8 → Slice Std.U8 →
    Result ((Std.Array Std.U8 16#usize) × (Slice Std.U8))

opaque low.aarch64.chacha20poly1305.open_aws_lc
  : Std.Array Std.U8 32#usize → Std.Array Std.U8 12#usize → Slice Std.U8 → Slice Std.U8 →
    Result ((Std.Array Std.U8 16#usize) × (Slice Std.U8))

/-! `cipher::ChaCha20`'s pyca/verified-garbage routines, behind one wrapper
each, whose contracts `Rind.Aarch64.VgChaCha20` restates. -/

opaque low.aarch64.chacha20.VgState.uninit : Result low.aarch64.chacha20.VgState

opaque low.aarch64.chacha20.VgState.init
  : low.aarch64.chacha20.VgState → Std.Array Std.U32 8#usize → Std.Array Std.U32 4#usize →
    Result low.aarch64.chacha20.VgState

opaque low.aarch64.chacha20.VgState.apply_neon
  : low.aarch64.chacha20.VgState → Slice Std.U8 →
    Result (Std.U32 × low.aarch64.chacha20.VgState × (Slice Std.U8))

opaque low.aarch64.chacha20.VgState.apply_sve2
  : low.aarch64.chacha20.VgState → low.aarch64.cpu.HaveSve2 → Slice Std.U8 →
    Result (Std.U32 × low.aarch64.chacha20.VgState × (Slice Std.U8))

/-! pyca/verified-garbage's AES-192-GCM on cores without SHA-3, whose cell
`Rind.Aarch64.VgAesGcm`'s axioms give their results. -/

/-- A fresh cell has the caller's feature token and no context.

```rust
    pub(crate) fn new(token: HaveCryptoExt) -> Self {
        Self {
            ctx: AtomicPtr::new(ptr::null_mut()),
            token,
        }
    }

```
-/
def low.aarch64.aes_gcm_vg.LazyVgKey.new (tok : low.aarch64.cpu.HaveCryptoExt) :
    Result low.aarch64.aes_gcm_vg.LazyVgKey := ok ⟨none, tok⟩

/-- A copy of the cell, holding its own copy of VG's context if one was made. -/
opaque low.aarch64.aes_gcm_vg.LazyVgKey.Insts.CoreCloneClone.clone
  : low.aarch64.aes_gcm_vg.LazyVgKey → Result low.aarch64.aes_gcm_vg.LazyVgKey

/-- Wiping and freeing VG's context, which no proof observes. -/
opaque low.aarch64.aes_gcm_vg.LazyVgKey.wipe
  : low.aarch64.aes_gcm_vg.LazyVgKey → Result low.aarch64.aes_gcm_vg.LazyVgKey

opaque low.aarch64.aes_gcm_vg.storePowers : List (BitVec 8) → Result low.aarch64.aes_gcm_vg.VgKey

/- The context passed to store_powers. aes_block_eq identifies the translated
encrypt_block with evalCipher on these thirteen round keys. -/
open rind.vale rind.simd in
def low.aarch64.aes_gcm_vg.VgKey.make (k : low.aarch64.aes.AesKey192) : Result low.aarch64.aes_gcm_vg.VgKey :=
  let h := storeBytes (evalCipher .AES_192 (loadBytes (Std.Array.repeat 16#usize 0#u8).val) k.round_keys.val)
  low.aarch64.aes_gcm_vg.storePowers
    (leSeqQuad32ToBytes k.round_keys.val ++ List.replicate 32 0 ++ h.val.map (·.bv))

/-- A miss makes a context. A racing initializer uses the same key. -/
def low.aarch64.aes_gcm_vg.LazyVgKey.get (c : low.aarch64.aes_gcm_vg.LazyVgKey) (k : low.aarch64.aes.AesKey192) :
    Result low.aarch64.aes_gcm_vg.VgKey :=
  match c.ctx with
  | none => low.aarch64.aes_gcm_vg.VgKey.make k
  | some vk => ok vk

opaque low.aarch64.aes_gcm_vg.VgKey.seal
  : low.aarch64.aes_gcm_vg.VgKey → Std.Array Std.U8 12#usize → Slice Std.U8 → Slice Std.U8 →
    Result ((Std.Array Std.U8 16#usize) × (Slice Std.U8))

opaque low.aarch64.aes_gcm_vg.VgKey.open
  : low.aarch64.aes_gcm_vg.VgKey → Std.Array Std.U8 12#usize → Slice Std.U8 → Slice Std.U8 →
    Std.Array Std.U8 16#usize → Result (Bool × (Slice Std.U8))

end rind.aarch64.symmetric
