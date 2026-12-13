module
public import Rind.Aarch64.S2nAesGcm
public import Rind.Aarch64.AesGcm8x192Ops
@[expose] public section
open Aeneas Aeneas.Std Result

/-!
# rind's copies of aws-lc's eight-way AES-192-GCM kernels on aarch64

`low::aarch64::aes_gcm::stitched` runs rind's structured copies of aws-lc's
`aesv8_gcm_8x_enc_192` and `aesv8_gcm_8x_dec_192` for an AES-192 key on a
table with `eight_way`, which cores with SHA3 build, on its whole blocks in
place.

The axioms `aesv8_gcm_8x_enc_192_spec` and `aesv8_gcm_8x_dec_192_spec`
restate rind's Lean theorems `rind.aarch64.gcm8x192.enc_correct` and
`dec_correct`, in `Rind/Aarch64/AesGcm8x192Kernel.lean`, which the same build
checks, as it builds every `Rind` module, as axioms about the opaque wrappers
`Rind.Aarch64.AesGcmModel` declares for the `asm_call!`s: the kernel checks
the proofs, but not the restatement, since Aeneas cannot reach the routines
through the opaque wrappers. The theorems are of `encProg` and `decProg`,
which `admin/prove lean` checks are the machine code of rind's naked
functions `aesv8_gcm_8x_enc_192` and `aesv8_gcm_8x_dec_192` as rind's Linux
release build emits them, run in rind's extension of pyca/verified-garbage's
AArch64 model, whose instructions `admin/prove vg` cosimulates against the
CPU. Apple's build assembles its own copies, each in a Mach-O section of its
own, and `admin/apple-bytes` (run by `admin/prove bytes`) checks they hold the
Linux build's bytes, so the axioms are of both.

The theorems' precondition, `KernelPre`, holds for every call `stitched`
makes, which is on `0 < n` blocks, `n < 2^57`: it passes the blocks as both
input and output, `128 n` as their length in bits, the tag, the counter
block, the 13 round keys and the 12-entry table; the routine may read the
keys and table and write the blocks, the tag, the counter block, and the 80
bytes below the stack pointer it saves `d8` to `d15` and the reduction
constant to; the blocks overlap none of the others, nor the counter block
the tag or the table, as distinct Rust objects do not, and none of them
overlaps those 80 bytes, as the free stack below the stack pointer does not;
a Rust slice does not wrap the address space; and the ABI keeps the stack
pointer 16-byte aligned. `KernelPost` gives each block, the tag, and the
counter block in lane order, the 16 bytes little endian as `loadBytes` reads
them: `keystream_eq` shows its keystream is `aesCtrBlock aes192Cipher` under
the round keys `GcmKernelIn` names, and its hash key `H` is
`aes192Cipher 0 rk`, whose twisted powers' `htable8` the table holds. The
restatement, and that the wrapper passes what `KernelPre` names, are
trusted.
-/

namespace rind.aarch64
open rind.aarch64.symmetric

open rind.s2n rind.simd rind.aarch64.gcm8x192 in
/-- `enc_correct`: from a state `KernelPre` holds of, `encProg` ends in one
`KernelPost` relates it to, where the blocks in place become their AES-192
CTR encryption, the tag the GHASH of the ciphertext from `tag0`, and the
counter block advances by the blocks. -/
axiom aesv8_gcm_8x_enc_192_spec (blocks : Slice (Std.Array U8 16#usize)) (tag ivec : Std.Array U8 16#usize)
    (keys : Std.Array core.core_arch.arm_shared.neon.uint8x16_t 13#usize)
    (htable : Std.Array core.core_arch.arm_shared.neon.uint64x2_t 12#usize) (tag0 : BitVec 128) (nonce : BitVec 96)
    (c : Nat) (rk : List (BitVec 128)) (inblock : Nat → BitVec 128) (h0 : 0 < blocks.length)
    (hn : blocks.length < 2 ^ 57)
    (hin : GcmKernelIn blocks tag ivec keys.val tag0 nonce c rk inblock)
    (hh : htable.val = htable8 (ghashTwist (aes192Cipher 0#128 rk))) :
    low.aarch64.aes_gcm.aesv8_gcm_8x_enc_192 blocks tag ivec keys htable ⦃ r =>
      GcmKernelOut aes192Cipher (nistCipherBlock aes192Cipher c nonce rk inblock) blocks.length tag0 nonce c rk
        inblock r ⦄

open rind.s2n rind.simd rind.aarch64.gcm8x192 in
/-- `dec_correct`: from a state `KernelPre` holds of, `decProg` ends in one
`KernelPost` relates it to, where the blocks in place become their AES-192
CTR decryption, the tag the GHASH of the ciphertext it was given from
`tag0`, and the counter block advances by the blocks. -/
axiom aesv8_gcm_8x_dec_192_spec (blocks : Slice (Std.Array U8 16#usize)) (tag ivec : Std.Array U8 16#usize)
    (keys : Std.Array core.core_arch.arm_shared.neon.uint8x16_t 13#usize)
    (htable : Std.Array core.core_arch.arm_shared.neon.uint64x2_t 12#usize) (tag0 : BitVec 128) (nonce : BitVec 96)
    (c : Nat) (rk : List (BitVec 128)) (inblock : Nat → BitVec 128) (h0 : 0 < blocks.length)
    (hn : blocks.length < 2 ^ 57)
    (hin : GcmKernelIn blocks tag ivec keys.val tag0 nonce c rk inblock)
    (hh : htable.val = htable8 (ghashTwist (aes192Cipher 0#128 rk))) :
    low.aarch64.aes_gcm.aesv8_gcm_8x_dec_192 blocks tag ivec keys htable ⦃ r =>
      GcmKernelOut aes192Cipher (nistInputBlock inblock) blocks.length tag0 nonce c rk inblock r ⦄

end rind.aarch64
