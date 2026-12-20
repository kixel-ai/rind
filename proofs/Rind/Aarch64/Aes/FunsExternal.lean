module
public import Rind.Aarch64.Funs
public import Rind.Aarch64.Aes.Types
public import Rind.Aarch64.AesGcmModel
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace rind.aarch64.aes

/-! AES-CBC's chained `AESE`, in inline assembly so that its destination is
the chaining register: modelled by hand as `vaeseq_u8` of its operands, the
`AESE` it runs, which `Rind.Aarch64.Neon` models and `admin/neon-vectors.rs`
tests. -/

def low.aarch64.aes_cbc.aese_chained (y b : core.core_arch.arm_shared.neon.uint8x16_t) :
    Result core.core_arch.arm_shared.neon.uint8x16_t :=
  core.core_arch.arm_shared.neon.generated.vaeseq_u8 y b

/-! The vpaes keys' `zeroable!` checks, opaque as their types are. The
compiler evaluates them, and no proof reads them. -/

opaque low.aarch64.vpaes_armv8.VpaesKey.Insts.RindLowGenericZeroiseZeroable.ZERO_VALID :
  Result Unit

opaque low.aarch64.vpaes_armv8.VpaesDecKey.Insts.RindLowGenericZeroiseZeroable.ZERO_VALID :
  Result Unit

/-! pyca/verified-garbage's AES-192-GCM on cores without SHA-3, whose cell
`Rind.Aarch64.VgAesGcm`'s axioms give their results. -/

/-- A fresh cell has the caller's feature token and no context.

```rust
    pub fn new(token: HaveCryptoExt) -> Self {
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

opaque low.aarch64.aes_gcm_vg.prepare : List (BitVec 8) → Result low.aarch64.aes_gcm_vg.VgKey

/- The context passed to prepare. aes_block_eq identifies the translated
encrypt_block with evalCipher on these thirteen round keys. -/
open rind.vale rind.simd in
def low.aarch64.aes_gcm_vg.VgKey.make (k : low.aarch64.aes.AesKey192) : Result low.aarch64.aes_gcm_vg.VgKey :=
  let round_keys := k.round_keys.val.map (fun rk => loadBytes rk.val)
  let h := storeBytes (evalCipher .AES_192 (loadBytes (Std.Array.repeat 16#usize 0#u8).val) round_keys)
  low.aarch64.aes_gcm_vg.prepare
    ((round_keys.map (fun rk => (storeBytes rk).val.map (·.bv))).flatten ++ List.replicate 32 (0#8) ++ h.val.map (·.bv))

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

end rind.aarch64.aes
