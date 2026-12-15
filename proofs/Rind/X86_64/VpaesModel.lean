module
public import Rind.X86_64.Funs
public import Rind.X86_64.Symmetric.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-!
# The Rust around the vpaes assembly calls

The constructors check the assembly return code. CBC passes a private
copy of the IV and discards it. Only the raw calls are opaque, including
the one-block and CTR wrappers which just supply the pointers.

```rust
impl VpaesKey {
    /// Expands a 16-, 24-, or 32-byte key.
    pub(crate) fn new(key: &[u8], _: HaveSsse3) -> Self {
        let mut r = Self {
            rd_key: [0; 60],
            rounds: 0,
        };
        // SAFETY: `key` holds `key_bits(key) / 8` bytes and `r` is an
        // `AES_KEY`. The
        // routines need only SSSE3, which the token proves.
        let ret = unsafe {
            asm_call!(unsafe extern "sysv64" vpaes_set_encrypt_key(key.as_ptr(), key_bits(key), &mut r))
        };
        // aws-lc's always succeeds.
        assert_eq!(ret, 0);
        r
    }

    /// The key's length in bytes, from the `nbits / 32 + 5` rounds that
    /// `vpaes_set_encrypt_key` stores.
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "a 128-, 192-, or 256-bit key stores 9, 11, or 13 rounds"
    )]
    pub(crate) fn key_len(&self) -> usize {
        (self.rounds as usize - 5) * 4
    }

    /// Encrypts one block.
    #[must_use]
    pub(crate) fn encrypt_block(&self, block: &[u8; 16]) -> [u8; 16] {
        let mut out = [0u8; 16];
        // SAFETY: `block` is one readable block and `out` one writable one,
        // and `self` an expanded key, which only a `HaveSsse3` token builds.
        unsafe {
            asm_call!(unsafe extern "sysv64" vpaes_encrypt(block.as_ptr(), out.as_mut_ptr(), self))
        };
        out
    }

    /// XORs counter-mode keystream into whole blocks.
    ///
    /// The counter blocks are `ivec`, then `ivec` with its last four bytes,
    /// a big-endian counter, incremented with 32-bit wrapping.
    pub(crate) fn ctr32(&self, ivec: &[u8; 16], inout: &mut [[u8; 16]]) {
        let io = inout.as_mut_ptr().cast::<u8>();
        // SAFETY: `inout` is `inout.len()` readable and writable blocks, which
        // aws-lc allows to alias, and `self` an expanded key, which only a
        // `HaveSsse3` token builds. The routine returns at once for zero
        // blocks.
        unsafe {
            asm_call!(unsafe extern "sysv64" vpaes_ctr32_encrypt_blocks(
                io,
                io,
                inout.len(),
                self,
                ivec,
            ))
        }
    }

    /// Encrypts whole blocks in place in CBC mode, the first chained from
    /// `iv`.
    pub(crate) fn cbc_encrypt(&self, iv: &[u8; 16], blocks: &mut [[u8; 16]]) {
        // SAFETY: as for `ctr32`; the routine returns at once for zero bytes.
        unsafe { cbc(blocks, (self as *const Self).cast(), iv, 1) }
    }
}

impl VpaesDecKey {
    /// Expands a 16-, 24-, or 32-byte key.
    pub(crate) fn new(key: &[u8], _: HaveSsse3) -> Self {
        let mut r = Self {
            rd_key: [0; 60],
            rounds: 0,
        };
        // SAFETY: `key` holds `key_bits(key) / 8` bytes and `r` is an
        // `AES_KEY`. The
        // routines need only SSSE3, which the token proves.
        let ret = unsafe {
            asm_call!(unsafe extern "sysv64" vpaes_set_decrypt_key(key.as_ptr(), key_bits(key), &mut r))
        };
        // aws-lc's always succeeds.
        assert_eq!(ret, 0);
        r
    }

    /// Decrypts one block in place.
    pub(crate) fn decrypt_block(&self, inout: &mut [u8; 16]) {
        let io = inout.as_mut_ptr();
        // SAFETY: `inout` is one readable and writable block, which aws-lc
        // allows to alias, and `self` an expanded decryption key, which only a
        // `HaveSsse3` token builds.
        unsafe { asm_call!(unsafe extern "sysv64" vpaes_decrypt(io, io, self)) }
    }

    /// Decrypts whole blocks in place in CBC mode, the first chained from
    /// `iv`.
    pub(crate) fn cbc_decrypt(&self, iv: &[u8; 16], blocks: &mut [[u8; 16]]) {
        // SAFETY: as for `decrypt_block`, over `blocks.len()` blocks; the
        // routine returns at once for zero bytes.
        unsafe { cbc(blocks, (self as *const Self).cast(), iv, 0) }
    }
}

unsafe fn cbc(blocks: &mut [[u8; 16]], key: *const u8, iv: &[u8; 16], enc: i32) {
    // The routine leaves the next IV here; CBC callers here start afresh.
    let mut ivec = *iv;
    let io = blocks.as_mut_ptr().cast::<u8>();
    // SAFETY: `blocks` is `16 * blocks.len()` readable and writable bytes,
    // which aws-lc allows to alias, and the caller vouches for `key`.
    unsafe {
        asm_call!(unsafe extern "sysv64" vpaes_cbc_encrypt(
            io,
            io,
            16 * blocks.len(),
            key,
            &mut ivec,
            enc,
        ))
    }
}

fn key_bits(key: &[u8]) -> u32 {
    match key.len() {
        16 => 128,
        24 => 192,
        32 => 256,
        _ => unreachable!("callers check the AES key length"),
    }
}

```
-/

namespace rind.x86_64.symmetric
namespace low.x86_64.vpaes_x86_64
open rind.x86_64.low.x86_64.vpaes_x86_64

def key_bits (key : Slice U8) : Result (BitVec 32) :=
  match key.length with
  | 16 => ok 128
  | 24 => ok 192
  | 32 => ok 256
  | _ => fail .panic

/-- The raw key setup calls return EAX and the initially zeroed output buffer. -/
opaque set_encrypt_key : Slice U8 → BitVec 32 → Result (BitVec 32 × VpaesKey)
opaque set_decrypt_key : Slice U8 → BitVec 32 → Result (BitVec 32 × VpaesDecKey)

def VpaesKey.new (key : Slice U8) (_ : low.x86_64.cpu.HaveSsse3) : Result VpaesKey := do
  let bits ← key_bits key
  let (ret, k) ← set_encrypt_key key bits
  if ret = 0 then ok k else fail .panic

def VpaesDecKey.new (key : Slice U8) (_ : low.x86_64.cpu.HaveSsse3) : Result VpaesDecKey := do
  let bits ← key_bits key
  let (ret, k) ← set_decrypt_key key bits
  if ret = 0 then ok k else fail .panic

/-- The derived clone copies both fields of the key. -/
def VpaesKey.Insts.CoreCloneClone.clone (key : VpaesKey) : Result VpaesKey := ok key

opaque VpaesKey.encrypt_block : VpaesKey → Std.Array U8 16#usize → Result (Std.Array U8 16#usize)
opaque VpaesDecKey.decrypt_block : VpaesDecKey → Std.Array U8 16#usize → Result (Std.Array U8 16#usize)

/-- The two legal source types of the cast key pointer. -/
inductive CbcKey where
  | enc (k : VpaesKey)
  | dec (k : VpaesDecKey)

opaque cbc_call : Slice (Std.Array U8 16#usize) → Nat → CbcKey → Std.Array U8 16#usize →
  BitVec 32 → Result (Slice (Std.Array U8 16#usize))

def cbc (blocks : Slice (Std.Array U8 16#usize)) (key : CbcKey) (iv : Std.Array U8 16#usize)
    (enc : BitVec 32) : Result (Slice (Std.Array U8 16#usize)) :=
  if 16 * blocks.length ≤ Usize.max then cbc_call blocks (16 * blocks.length) key iv enc
  else fail .panic

def VpaesKey.cbc_encrypt (k : VpaesKey) (iv : Std.Array U8 16#usize) (blocks : Slice (Std.Array U8 16#usize)) :=
  cbc blocks (.enc k) iv 1

def VpaesDecKey.cbc_decrypt (k : VpaesDecKey) (iv : Std.Array U8 16#usize) (blocks : Slice (Std.Array U8 16#usize)) :=
  cbc blocks (.dec k) iv 0

end low.x86_64.vpaes_x86_64
end rind.x86_64.symmetric
