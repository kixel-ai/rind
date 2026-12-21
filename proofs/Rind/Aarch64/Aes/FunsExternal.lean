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
its invocations to guard the argument order and key counts. The inverse
schedule call returns the keys that `aesBlock.invert_correct` proves are
stored in place at x0. The AES-128, AES-192 and AES-256 expansions return the keys
stored at x1 by `aesBlock.expand_correct`, `aesBlock.expand192_correct` and
`aesBlock.expand256_correct`, respectively.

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

unsafe fn aes128_expand(key: &[u8; 16]) -> [RoundKey; 11] {
    let mut out = core::mem::MaybeUninit::uninit();
    // SAFETY: the caller checked AES and the kernel writes all eleven
    // round keys before returning. Every byte pattern is valid.
    unsafe {
        asm_call!(unsafe extern "C" aes128_expand_asm(key, &mut out));
        out.assume_init()
    }
}

unsafe extern "C" fn aes128_expand_asm(
    key: &[u8; 16],
    out: &mut core::mem::MaybeUninit<[RoundKey; 11]>,
) {
    core::arch::naked_asm!(
        ".arch_extension aes",
        "ldr q0, [x0]",
        "movz w2, #0x0e0d",
        "movk w2, #0x0c0f, lsl #16",
        "dup v1.4s, w2",
        "movi v2.2d, #0",
        "str q0, [x1]",
        ".set .Lrk, 16",
        ".irp rc,1,2,4,8,16,32,64,128,27,54",
        "tbl v3.16b, {{v0.16b}}, v1.16b",
        "movz w2, #\\rc",
        "ext v4.16b, v2.16b, v0.16b, #12",
        "dup v5.4s, w2",
        "aese v3.16b, v2.16b",
        "eor v0.16b, v0.16b, v4.16b",
        "ext v4.16b, v2.16b, v0.16b, #8",
        "eor v0.16b, v0.16b, v5.16b",
        "eor v0.16b, v0.16b, v4.16b",
        "eor v0.16b, v0.16b, v3.16b",
        "str q0, [x1, #.Lrk]",
        ".set .Lrk, .Lrk + 16",
        ".endr",
        "ret",
    );
}

unsafe fn aes192_expand(key: &[u8; 24]) -> [RoundKey; 13] {
    let mut out = core::mem::MaybeUninit::uninit();
    // SAFETY: the caller checked AES and the kernel writes all thirteen
    // round keys before returning. Every byte pattern is valid.
    unsafe {
        asm_call!(unsafe extern "C" aes192_expand_asm(key, &mut out));
        out.assume_init()
    }
}

unsafe extern "C" fn aes192_expand_asm(
    key: &[u8; 24],
    out: &mut core::mem::MaybeUninit<[RoundKey; 13]>,
) {
    core::arch::naked_asm!(
        ".arch_extension aes",
        "ldr q0, [x0]",
        "movi v6.2d, #0",
        "ldr x2, [x0, #16]",
        "ins v6.d[0], x2",
        "movz w2, #0x0605",
        "movk w2, #0x0407, lsl #16",
        "dup v1.4s, w2",
        "movi v2.2d, #0",
        "str q0, [x1]",
        ".macro aes192_step rc, first, second=0",
        "tbl v3.16b, {{v6.16b}}, v1.16b",
        "movz w2, #\\rc",
        "ext v4.16b, v2.16b, v0.16b, #12",
        "dup v5.4s, w2",
        "aese v3.16b, v2.16b",
        "eor v0.16b, v0.16b, v4.16b",
        "ext v4.16b, v2.16b, v0.16b, #8",
        "eor v0.16b, v0.16b, v5.16b",
        "eor v0.16b, v0.16b, v4.16b",
        "eor v0.16b, v0.16b, v3.16b",
        ".if \\second",
        "zip1 v7.2d, v6.2d, v0.2d",
        "str q7, [x1, #\\first]",
        ".else",
        "str q0, [x1, #\\first]",
        ".endif",
        ".if \\rc != 128",
        "dup v5.4s, v0.s[3]",
        "ext v4.16b, v2.16b, v6.16b, #12",
        "eor v6.16b, v6.16b, v4.16b",
        "eor v6.16b, v6.16b, v5.16b",
        ".if \\second",
        "ext v7.16b, v0.16b, v6.16b, #8",
        "str q7, [x1, #\\second]",
        ".endif",
        ".endif",
        ".endm",
        "aes192_step 1, 16, 32",
        "aes192_step 2, 48",
        "aes192_step 4, 64, 80",
        "aes192_step 8, 96",
        "aes192_step 16, 112, 128",
        "aes192_step 32, 144",
        "aes192_step 64, 160, 176",
        "aes192_step 128, 192",
        "ret",
    );
}

unsafe fn aes256_expand(key: &[u8; 32]) -> [RoundKey; 15] {
    let mut out = core::mem::MaybeUninit::uninit();
    // SAFETY: the caller checked AES and the kernel writes all fifteen
    // round keys before returning. Every byte pattern is valid.
    unsafe {
        asm_call!(unsafe extern "C" aes256_expand_asm(key, &mut out));
        out.assume_init()
    }
}

unsafe extern "C" fn aes256_expand_asm(
    key: &[u8; 32],
    out: &mut core::mem::MaybeUninit<[RoundKey; 15]>,
) {
    core::arch::naked_asm!(
        ".arch_extension aes",
        "ldr q0, [x0]",
        "ldr q6, [x0, #16]",
        "movz w2, #0x0e0d",
        "movk w2, #0x0c0f, lsl #16",
        "dup v1.4s, w2",
        "movi v2.2d, #0",
        "stp q0, q6, [x1]",
        ".set .Lrk, 32",
        ".irp rc,1,2,4,8,16,32",
        "tbl v3.16b, {{v6.16b}}, v1.16b",
        "movz w2, #\\rc",
        "ext v4.16b, v2.16b, v0.16b, #12",
        "dup v5.4s, w2",
        "aese v3.16b, v2.16b",
        "eor v0.16b, v0.16b, v4.16b",
        "ext v4.16b, v2.16b, v0.16b, #8",
        "eor v0.16b, v0.16b, v5.16b",
        "eor v0.16b, v0.16b, v4.16b",
        "eor v0.16b, v0.16b, v3.16b",
        "dup v5.4s, v0.s[3]",
        "aese v5.16b, v2.16b",
        "ext v4.16b, v2.16b, v6.16b, #12",
        "eor v6.16b, v6.16b, v4.16b",
        "ext v4.16b, v2.16b, v6.16b, #8",
        "eor v6.16b, v6.16b, v4.16b",
        "eor v6.16b, v6.16b, v5.16b",
        "stp q0, q6, [x1, #.Lrk]",
        ".set .Lrk, .Lrk + 32",
        ".endr",
        "tbl v3.16b, {{v6.16b}}, v1.16b",
        "movz w2, #64",
        "ext v4.16b, v2.16b, v0.16b, #12",
        "dup v5.4s, w2",
        "aese v3.16b, v2.16b",
        "eor v0.16b, v0.16b, v4.16b",
        "ext v4.16b, v2.16b, v0.16b, #8",
        "eor v0.16b, v0.16b, v5.16b",
        "eor v0.16b, v0.16b, v4.16b",
        "eor v0.16b, v0.16b, v3.16b",
        "str q0, [x1, #.Lrk]",
        "ret",
    );
}

macro_rules! aes_invert_kernel {
    ($name:ident, $keys:literal) => {
        #[unsafe(naked)]
        unsafe extern "C" fn $name(keys: &mut [RoundKey; $keys]) {
            core::arch::naked_asm!(
                ".arch_extension aes",
                ".irp r,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30",
                ".if (\\r - 16) <= {last}",
                "ldr q\\r, [x0, #16 * ({last} - (\\r - 16))]",
                ".if (\\r > 16) && (\\r - 16 < {last})",
                "aesimc v\\r\\().16b, v\\r\\().16b",
                ".endif",
                ".endif",
                ".endr",
                ".irp r,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30",
                ".if (\\r - 16) <= {last}",
                "str q\\r, [x0, #16 * (\\r - 16)]",
                ".endif",
                ".endr",
                "ret",
                last = const $keys - 1,
            );
        }
    };
}

aes_invert_kernel!(aes128_invert_asm, 11);

aes_invert_kernel!(aes192_invert_asm, 13);

aes_invert_kernel!(aes256_invert_asm, 15);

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

open rind.vale rind.simd in
def low.aarch64.aes.aes128_expand (key : Std.Array U8 16#usize) :
    Result (Std.Array (Std.Array U8 16#usize) 11#usize) :=
  ok (Std.Array.from ((keyToRoundKeys .AES_128 (seqNat8ToSeqNat32LE (key.val.map (·.bv)))).map bytesOf)
    (by simp [keyToRoundKeys_eq, nr]))

open rind.vale rind.simd in
def low.aarch64.aes.aes192_expand (key : Std.Array U8 24#usize) :
    Result (Std.Array (Std.Array U8 16#usize) 13#usize) :=
  ok (Std.Array.from ((keyToRoundKeys .AES_192 (seqNat8ToSeqNat32LE (key.val.map (·.bv)))).map bytesOf)
    (by simp [keyToRoundKeys_eq, nr]))

open rind.vale rind.simd in
def low.aarch64.aes.aes256_expand (key : Std.Array U8 32#usize) :
    Result (Std.Array (Std.Array U8 16#usize) 15#usize) :=
  ok (Std.Array.from ((keyToRoundKeys .AES_256 (seqNat8ToSeqNat32LE (key.val.map (·.bv)))).map bytesOf)
    (by simp [keyToRoundKeys_eq, nr]))

open rind.vale rind.simd in
def invertKeys {N : Usize} (alg : Algorithm) (h : N.val = nr alg + 1)
    (keys : Std.Array (Std.Array U8 16#usize) N) : Result (Std.Array (Std.Array U8 16#usize) N) :=
  ok (Std.Array.from ((eqInvRoundKeys alg (keys.val.map fun k => loadBytes k.val)).reverse.map bytesOf)
    (by simp [eqInvRoundKeys, h]))

def low.aarch64.aes.aes128_invert_asm := invertKeys (N := 11#usize) .AES_128 rfl
def low.aarch64.aes.aes192_invert_asm := invertKeys (N := 13#usize) .AES_192 rfl
def low.aarch64.aes.aes256_invert_asm := invertKeys (N := 15#usize) .AES_256 rfl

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

end aes
end rind.aarch64
