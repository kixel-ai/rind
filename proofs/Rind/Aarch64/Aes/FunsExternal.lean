module
public import Rind.Aarch64.Funs
public import Rind.Aarch64.Aes.Types
public import Rind.Aarch64.AesGcmModel
public import Rind.Aarch64.AesBlock
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace rind.aarch64

/-! The single-block calls return the value `aesBlock.correct` proves is
stored at x2 for encryption and x0 for decryption. Quote the macro and
its invocations to guard the argument order and key counts.

```rust
macro_rules! aes_block_kernel {
    ($name:ident, $keys:literal, encrypt) => {
        aes_block_kernel!($name, $keys, "aese", "aesmc", "x2", &[u8; 16], out);
    };
    ($name:ident, $keys:literal, decrypt) => {
        aes_block_kernel!($name, $keys, "aesd", "aesimc", "x0", &mut [u8; 16]);
    };
    ($name:ident, $keys:literal, $round:literal, $mix:literal, $dest:literal, $ty:ty $(, $out:ident)?) => {
        #[unsafe(naked)]
        unsafe extern "C" fn $name(block: $ty, round_keys: &[RoundKey; $keys] $(, $out: &mut [u8; 16])?) {
            core::arch::naked_asm!(
                ".arch_extension aes",
                "ldr q0, [x0]",
                ".set .Laes_key_offset, 0",
                ".rept {middle}",
                "ldr q1, [x1, #.Laes_key_offset]",
                concat!($round, " v0.16b, v1.16b"),
                concat!($mix, " v0.16b, v0.16b"),
                ".set .Laes_key_offset, .Laes_key_offset + 16",
                ".endr",
                "ldr q1, [x1, #.Laes_key_offset]",
                concat!($round, " v0.16b, v1.16b"),
                "ldr q1, [x1, #.Laes_key_offset + 16]",
                "eor v0.16b, v0.16b, v1.16b",
                concat!("str q0, [", $dest, "]"),
                "ret",
                middle = const $keys - 2,
            );
        }
    };
}

aes_block_kernel!(aes128_block_asm, 11, encrypt);

aes_block_kernel!(aes192_block_asm, 13, encrypt);

aes_block_kernel!(aes256_block_asm, 15, encrypt);

aes_block_kernel!(aes128_block_dec_asm, 11, decrypt);

aes_block_kernel!(aes192_block_dec_asm, 13, decrypt);

aes_block_kernel!(aes256_block_dec_asm, 15, decrypt);

```
-/
open rind.simd in
def encBlock {N : Usize} (b : Std.Array U8 16#usize) (keys : Std.Array (Std.Array U8 16#usize) N)
    (_out : Std.Array U8 16#usize) : Result (Std.Array U8 16#usize) :=
  ok (storeBytes (aesBlock.result false (N.val - 1) (loadBytes b.val) (keys.val.map (fun k => loadBytes k.val))))

open rind.simd in
def decBlock {N : Usize} (b : Std.Array U8 16#usize) (keys : Std.Array (Std.Array U8 16#usize) N) :
    Result (Std.Array U8 16#usize) :=
  ok (storeBytes (aesBlock.result true (N.val - 1) (loadBytes b.val) (keys.val.map (fun k => loadBytes k.val))))

namespace aes
def low.aarch64.aes.aes128_block_asm := encBlock (N := 11#usize)
def low.aarch64.aes.aes192_block_asm := encBlock (N := 13#usize)
def low.aarch64.aes.aes256_block_asm := encBlock (N := 15#usize)
def low.aarch64.aes.aes128_block_dec_asm := decBlock (N := 11#usize)
def low.aarch64.aes.aes192_block_dec_asm := decBlock (N := 13#usize)
def low.aarch64.aes.aes256_block_dec_asm := decBlock (N := 15#usize)


/-! AES-CBC's chained `AESE`, in inline assembly so that its destination is
the chaining register: modelled by hand as `vaeseq_u8` of its operands, the
`AESE` it runs, which `Rind.Aarch64.Neon` models and `admin/neon-vectors.rs`
tests. -/

def low.aarch64.aes_cbc.aese_chained (y b : core.core_arch.arm_shared.neon.uint8x16_t) :
    Result core.core_arch.arm_shared.neon.uint8x16_t :=
  core.core_arch.arm_shared.neon.generated.vaeseq_u8 y b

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

end aes
end rind.aarch64
