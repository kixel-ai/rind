module
public import Rind.Aarch64.Funs
public import Rind.Aarch64.Aes.Types
public import Rind.Aarch64.AesGcmBytes
public import Rind.Aarch64.Aes.AssemblyExternal
public import Rind.Aarch64.AesBlock
public import Rind.Aarch64.AesCbc
public import Rind.AesModesBytes
public import Rind.AesModes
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
`aesBlock.expand256_correct`, respectively. The CTR helpers return the chunks
`aesBlock.ctr8_correct` proves the kernels leave at x2: the helpers are bound
in place of the kernels, which take a raw pointer, and pass them the slice's
pointer and length, which the kernels need nonzero.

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

macro_rules! aes_ctr8_kernel {
    ($asm:ident, $name:ident, $section:literal, $keys:literal, [$($a:literal $b:literal),*]) => {
        #[unsafe(naked)]
        #[cfg_attr(target_vendor = "apple", unsafe(link_section = $section))]
        unsafe extern "C" fn $asm(
            nonce: &[u8; 12],
            round_keys: &[RoundKey; $keys],
            chunks: *mut [u8; 128],
            count: usize,
            counter: u32,
        ) {
            core::arch::naked_asm!(
                ".p2align 6",
                ".arch_extension aes",
                "ldr x5, [x0]",
                "ldr w6, [x0, #8]",
                "ins v16.d[0], x5",
                "ins v16.s[2], w6",
                $(concat!("ldp q", $a, ", q", $b, ", [x1, #(16 * (", $a, " - 17))]"),)*
                "ldr q{last}, [x1, #(16 * ({last} - 17))]",
                ".p2align 6",
                "1:",
                "sub x3, x3, #1",
                "ldp q17, q18, [x1]",
                ".irp r,0,1,2,3,4,5,6,7",
                "add w5, w4, #\\r",
                "mov v\\r\\().16b, v16.16b",
                "rev w5, w5",
                "ins v\\r\\().s[3], w5",
                ".endr",
                concat!(".irp k,17,18" $(, ",", $a, ",", $b)*),
                "aese v0.16b, v\\k\\().16b",
                ".if \\k - {penult}",
                "aesmc v0.16b, v0.16b",
                ".endif",
                "aese v1.16b, v\\k\\().16b",
                ".if \\k - {penult}",
                "aesmc v1.16b, v1.16b",
                ".endif",
                "aese v2.16b, v\\k\\().16b",
                ".if \\k - {penult}",
                "aesmc v2.16b, v2.16b",
                ".endif",
                "aese v3.16b, v\\k\\().16b",
                ".if \\k - {penult}",
                "aesmc v3.16b, v3.16b",
                ".endif",
                "aese v4.16b, v\\k\\().16b",
                ".if \\k - {penult}",
                "aesmc v4.16b, v4.16b",
                ".endif",
                "aese v5.16b, v\\k\\().16b",
                ".if \\k - {penult}",
                "aesmc v5.16b, v5.16b",
                ".endif",
                "aese v6.16b, v\\k\\().16b",
                ".if \\k - {penult}",
                "aesmc v6.16b, v6.16b",
                ".endif",
                "aese v7.16b, v\\k\\().16b",
                ".if \\k - {penult}",
                "aesmc v7.16b, v7.16b",
                ".endif",
                ".endr",
                ".irp r,0,1,2,3,4,5,6,7",
                "eor v\\r\\().16b, v\\r\\().16b, v{last}.16b",
                ".endr",
                "ldp q17, q18, [x2]",
                "eor v0.16b, v0.16b, v17.16b",
                "eor v1.16b, v1.16b, v18.16b",
                "stp q0, q1, [x2]",
                "ldp q17, q18, [x2, #32]",
                "eor v2.16b, v2.16b, v17.16b",
                "eor v3.16b, v3.16b, v18.16b",
                "stp q2, q3, [x2, #32]",
                "ldp q17, q18, [x2, #64]",
                "eor v4.16b, v4.16b, v17.16b",
                "eor v5.16b, v5.16b, v18.16b",
                "stp q4, q5, [x2, #64]",
                "ldp q17, q18, [x2, #96]",
                "eor v6.16b, v6.16b, v17.16b",
                "eor v7.16b, v7.16b, v18.16b",
                "stp q6, q7, [x2, #96]",
                "add x2, x2, #128",
                "add w4, w4, #8",
                "cbnz x3, 1b",
                "ret",
                penult = const $keys + 15,
                last = const $keys + 16,
            );
        }

        /// XORs keystream into every block of `chunks` from the counter
        /// blocks `nonce` followed by the big-endian `counter`, `counter +
        /// 1`, and so on, wrapping within 32 bits.
        fn $name(nonce: &[u8; 12], round_keys: &[RoundKey; $keys], chunks: &mut [[u8; 128]], counter: u32) {
            if chunks.is_empty() {
                return;
            }
            // SAFETY: only a HaveCryptoExt token builds the keys these
            // schedules come from. The kernel reads the nonce and schedule
            // and XORs in place the `chunks.len()` chunks at `chunks`, at
            // least one, as its loop tests the count only after a chunk.
            unsafe {
                asm_call!(unsafe extern "C" $asm(
                    nonce,
                    round_keys,
                    chunks.as_mut_ptr(),
                    chunks.len(),
                    counter
                ))
            }
        }
    };
}

aes_ctr8_kernel!(aes128_ctr8_asm, aes128_ctr8, "__TEXT,__text_ctr128", 11,
    [19 20, 21 22, 23 24, 25 26]);
aes_ctr8_kernel!(aes192_ctr8_asm, aes192_ctr8, "__TEXT,__text_ctr192", 13,
    [19 20, 21 22, 23 24, 25 26, 27 28]);
aes_ctr8_kernel!(aes256_ctr8_asm, aes256_ctr8, "__TEXT,__text_ctr256", 15,
    [19 20, 21 22, 23 24, 25 26, 27 28, 29 30]);

impl Ctr8 for HwKey {
    fn ctr8(&self, nonce: &[u8; 12], counter: u32, chunks: &mut [[u8; 128]]) {
        match self {
            Self::Aes128(key) => aes128_ctr8(nonce, key.round_keys(), chunks, counter),
            Self::Aes192(key) => aes192_ctr8(nonce, key.round_keys(), chunks, counter),
            Self::Aes256(key) => aes256_ctr8(nonce, key.round_keys(), chunks, counter),
        }
    }
}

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

open rind.simd in
/-- The chunks `aesBlock.ctr8_correct` proves the CTR kernels leave: block `i`
of all the chunks' 16-byte blocks, loaded, XORed with block `i` of
`aesBlock.keystream` from the loaded nonce, the counter and the loaded round
keys, and stored. The RindIsa program's leakage contract is
`aesBlock.ctr8_constant_time`. -/
def ctrChunks {N : Usize} (nonce : Std.Array U8 12#usize) (keys : Std.Array (Std.Array U8 16#usize) N)
    (chunks : Slice (Std.Array U8 128#usize)) (counter : U32) : Result (Slice (Std.Array U8 128#usize)) :=
  let ks := aesBlock.keystream (N.val - 1) ((loadBytes nonce.val).setWidth 96) counter.bv
    (keys.val.map fun k => loadBytes k.val)
  ok (.from (chunks.val.mapIdx fun c (chunk : Std.Array U8 128#usize) =>
      Std.Array.from (((List.range 8).map fun j =>
        storeBytes (loadBytes ((chunk.val.drop (16 * j)).take 16) ^^^ ks (8 * c + j))).flatMap (·.val))
      (by rw [rind.modes.length_flatMap16]; simp))
    (by simp))

/-! The safe CBC helpers pass the IV, round keys, slice pointer and block count
in x0–x3. The empty-slice return leaves the same empty result.

```rust
macro_rules! aes_cbc_encrypt_kernel {
    ($asm:ident, $name:ident, $keys:literal, $section:literal) => {
        #[unsafe(naked)]
        #[cfg_attr(target_vendor = "apple", unsafe(link_section = $section))]
        unsafe extern "C" fn $asm(
            iv: &[u8; 16],
            round_keys: &[RoundKey; $keys],
            blocks: *mut [u8; 16],
            count: usize,
        ) {
            core::arch::naked_asm!(
                ".arch_extension aes",
                // v31 holds the chain before its final XOR. Fold that key
                // into the first round and compensate for it in the IV.
                "ldr q16, [x1, #(16 * ({keys} - 1))]",
                "ldr q17, [x1]",
                "eor v17.16b, v17.16b, v16.16b",
                ".irp k,18,19,20,21,22,23,24,25,26,27,28,29,30",
                ".if \\k <= {penult}",
                "ldr q\\k, [x1, #(16 * (\\k - 17))]",
                ".endif",
                ".endr",
                "ldr q31, [x0]",
                "eor v31.16b, v31.16b, v16.16b",
                "cbz x3, 2f",
                "1:",
                "ldr q0, [x2]",
                "eor v0.16b, v0.16b, v17.16b",
                "aese v31.16b, v0.16b",
                "aesmc v31.16b, v31.16b",
                ".irp k,18,19,20,21,22,23,24,25,26,27,28,29,30",
                ".if \\k <= {penult}",
                "aese v31.16b, v\\k\\().16b",
                ".if \\k < {penult}",
                "aesmc v31.16b, v31.16b",
                ".endif",
                ".endif",
                ".endr",
                "eor v0.16b, v31.16b, v16.16b",
                "str q0, [x2]",
                "add x2, x2, #16",
                "subs x3, x3, #1",
                "b.ne 1b",
                "2:",
                "ret",
                keys = const $keys,
                penult = const $keys + 15,
            );
        }

        fn $name(iv: &[u8; 16], round_keys: &[RoundKey; $keys], blocks: &mut [[u8; 16]]) {
            if blocks.is_empty() {
                return;
            }
            // SAFETY: the hardware key token selects this routine, and the
            // kernel reads only the schedule and IV and writes `blocks`.
            unsafe {
                asm_call!(unsafe extern "C" $asm(
                    iv,
                    round_keys,
                    blocks.as_mut_ptr(),
                    blocks.len()
                ))
            }
        }
    };
}

aes_cbc_encrypt_kernel!(
    aes128_cbc_encrypt_asm,
    aes128_cbc_encrypt,
    11,
    "__TEXT,__text_cbc_e128"
);
aes_cbc_encrypt_kernel!(
    aes192_cbc_encrypt_asm,
    aes192_cbc_encrypt,
    13,
    "__TEXT,__text_cbc_e192"
);
aes_cbc_encrypt_kernel!(
    aes256_cbc_encrypt_asm,
    aes256_cbc_encrypt,
    15,
    "__TEXT,__text_cbc_e256"
);

macro_rules! aes_cbc_decrypt_kernel {
    ($asm:ident, $name:ident, $keys:literal, $section:literal) => {
        #[unsafe(naked)]
        #[cfg_attr(target_vendor = "apple", unsafe(link_section = $section))]
        unsafe extern "C" fn $asm(
            iv: &[u8; 16],
            round_keys: &[RoundKey; $keys],
            blocks: *mut [u8; 16],
            count: usize,
        ) {
            core::arch::naked_asm!(
                ".arch_extension aes",
                "cbz x3, 4f",
                "ldr q31, [x0]",
                ".irp k,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30",
                ".if \\k <= {last}",
                "ldr q\\k, [x1, #(16 * (\\k - 16))]",
                ".endif",
                ".endr",
                "lsr x4, x3, #3",
                "and x5, x3, #7",
                "cbz x4, 2f",
                "1:",
                "ldr q16, [x1]",
                "ldr q17, [x1, #16]",
                "ldp q0, q1, [x2]",
                "ldp q2, q3, [x2, #32]",
                "ldp q4, q5, [x2, #64]",
                "ldp q6, q7, [x2, #96]",
                ".irp k,16,17,18,19,20,21,22,23,24,25,26,27,28,29",
                ".if \\k < {last}",
                ".irp r,v0.16b,v1.16b,v2.16b,v3.16b,v4.16b,v5.16b,v6.16b,v7.16b",
                "aesd \\r, v\\k\\().16b",
                ".if \\k + 1 < {last}",
                "aesimc \\r, \\r",
                ".endif",
                ".endr",
                ".endif",
                ".endr",
                // Reuse the first two key registers for the previous
                // ciphertexts. Save block seven before overwriting it.
                "ldp q16, q17, [x2, #96]",
                "eor v7.16b, v7.16b, v{last}.16b",
                "eor v7.16b, v7.16b, v16.16b",
                "ldp q16, q17, [x2, #64]",
                "eor v6.16b, v6.16b, v{last}.16b",
                "eor v6.16b, v6.16b, v17.16b",
                "eor v5.16b, v5.16b, v{last}.16b",
                "eor v5.16b, v5.16b, v16.16b",
                "ldp q16, q17, [x2, #32]",
                "eor v4.16b, v4.16b, v{last}.16b",
                "eor v4.16b, v4.16b, v17.16b",
                "eor v3.16b, v3.16b, v{last}.16b",
                "eor v3.16b, v3.16b, v16.16b",
                "stp q4, q5, [x2, #64]",
                "ldp q16, q17, [x2]",
                "eor v2.16b, v2.16b, v{last}.16b",
                "eor v2.16b, v2.16b, v17.16b",
                "eor v1.16b, v1.16b, v{last}.16b",
                "eor v1.16b, v1.16b, v16.16b",
                "eor v0.16b, v0.16b, v{last}.16b",
                "eor v0.16b, v0.16b, v31.16b",
                "ldr q17, [x2, #112]",
                "mov v31.16b, v17.16b",
                "stp q6, q7, [x2, #96]",
                "stp q2, q3, [x2, #32]",
                "stp q0, q1, [x2]",
                "add x2, x2, #128",
                "subs x4, x4, #1",
                "b.ne 1b",
                "2:",
                "cbz x5, 4f",
                "3:",
                "ldr q16, [x1]",
                "ldr q17, [x1, #16]",
                "ldr q0, [x2]",
                ".irp k,16,17,18,19,20,21,22,23,24,25,26,27,28,29",
                ".if \\k < {last}",
                "aesd v0.16b, v\\k\\().16b",
                ".if \\k + 1 < {last}",
                "aesimc v0.16b, v0.16b",
                ".endif",
                ".endif",
                ".endr",
                "ldr q16, [x2]",
                "eor v0.16b, v0.16b, v{last}.16b",
                "eor v0.16b, v0.16b, v31.16b",
                "str q0, [x2]",
                "mov v31.16b, v16.16b",
                "add x2, x2, #16",
                "subs x5, x5, #1",
                "b.ne 3b",
                "4:",
                "ret",
                last = const $keys + 15,
            );
        }

        fn $name(iv: &[u8; 16], round_keys: &[RoundKey; $keys], blocks: &mut [[u8; 16]]) {
            if blocks.is_empty() {
                return;
            }
            // SAFETY: the hardware key token selects this routine, and the
            // kernel reads only the schedule and IV and writes `blocks`.
            unsafe {
                asm_call!(unsafe extern "C" $asm(
                    iv,
                    round_keys,
                    blocks.as_mut_ptr(),
                    blocks.len()
                ))
            }
        }
    };
}

aes_cbc_decrypt_kernel!(
    aes128_cbc_decrypt_asm,
    aes128_cbc_decrypt,
    11,
    "__TEXT,__text_cbc_d128"
);
aes_cbc_decrypt_kernel!(
    aes192_cbc_decrypt_asm,
    aes192_cbc_decrypt,
    13,
    "__TEXT,__text_cbc_d192"
);
aes_cbc_decrypt_kernel!(
    aes256_cbc_decrypt_asm,
    aes256_cbc_decrypt,
    15,
    "__TEXT,__text_cbc_d256"
);

```
-/

namespace aes
def low.aarch64.aes_ctr.aes128_ctr8 := ctrChunks (N := 11#usize)
def low.aarch64.aes_ctr.aes192_ctr8 := ctrChunks (N := 13#usize)
def low.aarch64.aes_ctr.aes256_ctr8 := ctrChunks (N := 15#usize)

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

open rind.simd in
def cbcBlocks (bs : Slice (Std.Array U8 16#usize)) (f : Nat → BitVec 128) :
    Slice (Std.Array U8 16#usize) :=
  Slice.from ((List.range bs.length).map fun i => storeBytes (f i))
    (by rw [List.length_map, List.length_range]; exact Slice.length_ineq bs)

open rind.simd in
def cbcArgs {N : Usize} (iv : Std.Array U8 16#usize)
    (keys : Std.Array (Std.Array U8 16#usize) N)
    (blocks : Slice (Std.Array U8 16#usize)) : aesBlock.Cbc :=
  ⟨N.val - 1, keys.val.map (fun k => loadBytes k.val), loadBytes iv.val,
    fun i => loadBytes blocks.val[i]!.val⟩

/-- The exact blocks stored by `aesBlock.cbcEnc_correct` and `aesBlock.cbcDec_correct`. -/
def cbcApply {N : Usize} (dec : Bool) (iv : Std.Array U8 16#usize)
    (keys : Std.Array (Std.Array U8 16#usize) N)
    (blocks : Slice (Std.Array U8 16#usize)) :
    Result (Slice (Std.Array U8 16#usize)) :=
  ok (cbcBlocks blocks ((cbcArgs iv keys blocks).output dec))

def low.aarch64.aes_cbc.aes128_cbc_encrypt := cbcApply (N := 11#usize) false
def low.aarch64.aes_cbc.aes192_cbc_encrypt := cbcApply (N := 13#usize) false
def low.aarch64.aes_cbc.aes256_cbc_encrypt := cbcApply (N := 15#usize) false
def low.aarch64.aes_cbc.aes128_cbc_decrypt := cbcApply (N := 11#usize) true
def low.aarch64.aes_cbc.aes192_cbc_decrypt := cbcApply (N := 13#usize) true
def low.aarch64.aes_cbc.aes256_cbc_decrypt := cbcApply (N := 15#usize) true

/-- Lean's slices have no addresses, so `KernelBuffersLow` leaves the answer
open.

```rust
fn in_low_half(blocks: &[[u8; 16]]) -> bool {
    blocks.as_ptr().addr() < (1 << 63) - size_of_val(blocks)
}

```
-/
def low.aarch64.aes_gcm.in_low_half (blocks : Slice (Std.Array U8 16#usize)) : Result Bool :=
  ok (low.aarch64.aes_gcm.KernelBuffersLow blocks)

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
