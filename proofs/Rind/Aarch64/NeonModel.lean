module
public import Rind.Aarch64.Symmetric.Types
public import Rind.Aarch64.Neon
public import Rind.S2nGcm
public import Rind.GhashSpec
@[expose] public section
set_option linter.dupNamespace false
open Aeneas Aeneas.Std Result rind.vale rind.simd

/-!
# The raw-pointer wrappers for AArch64 without the crypto extension

The keys retain the parameters indexing the assembly postconditions.
`VpaesBinding` proves these operations agree with the machine code on
the corresponding schedules and twisted table. Clone copies these
representations. CBC discards the updated local IV.

```rust
#[repr(C, align(16))]
#[derive(Clone)]
pub(crate) struct VpaesKey {
    rd_key: [u32; 60],
    rounds: u32,
}

impl VpaesKey {
    /// Expands a 16-, 24-, or 32-byte key.
    pub(crate) fn new(key: &[u8]) -> Self {
        let mut r = Self {
            rd_key: [0; 60],
            rounds: 0,
        };
        // SAFETY: `key` holds `key_bits(key) / 8` bytes and `r` is an
        // `AES_KEY`. The
        // routines need only NEON, which rind requires.
        let ret = unsafe {
            asm_call!(unsafe extern "C" vpaes_set_encrypt_key(key.as_ptr(), key_bits(key), &mut r))
        };
        // aws-lc's always succeeds.
        assert_eq!(ret, 0);
        r
    }

    /// The key's length in bytes, from the `nbits / 32 + 5` rounds that
    /// `vpaes_set_encrypt_key` stores.
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "the stored rounds are 9, 11 or 13, so the result is 16 to 32"
    )]
    pub(crate) fn key_len(&self) -> usize {
        (self.rounds as usize - 5) * 4
    }

    /// Encrypts one block.
    #[must_use]
    pub(crate) fn encrypt_block(&self, block: &[u8; 16]) -> [u8; 16] {
        let mut out = [0u8; 16];
        // SAFETY: `block` is one readable block and `out` one writable one,
        // and `self` an expanded key.
        unsafe {
            asm_call!(unsafe extern "C" vpaes_encrypt(block.as_ptr(), out.as_mut_ptr(), self))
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
        // aws-lc allows to alias, and `self` an expanded key. The routine
        // returns at once for zero blocks.
        unsafe {
            asm_call!(unsafe extern "C" vpaes_ctr32_encrypt_blocks(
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
        // SAFETY: `self` is an expanded encryption key.
        unsafe { cbc(blocks, (self as *const Self).cast(), iv, 1) }
    }
}

#[repr(C, align(16))]
pub(crate) struct VpaesDecKey {
    rd_key: [u32; 60],
    rounds: u32,
}

impl VpaesDecKey {
    /// Expands a 16-, 24-, or 32-byte key.
    pub(crate) fn new(key: &[u8]) -> Self {
        let mut r = Self {
            rd_key: [0; 60],
            rounds: 0,
        };
        // SAFETY: `key` holds `key_bits(key) / 8` bytes and `r` is an
        // `AES_KEY`. The
        // routines need only NEON, which rind requires.
        let ret = unsafe {
            asm_call!(unsafe extern "C" vpaes_set_decrypt_key(key.as_ptr(), key_bits(key), &mut r))
        };
        // aws-lc's always succeeds.
        assert_eq!(ret, 0);
        r
    }

    /// Decrypts one block in place.
    pub(crate) fn decrypt_block(&self, inout: &mut [u8; 16]) {
        let io = inout.as_mut_ptr();
        // SAFETY: `inout` is one readable and writable block, which aws-lc
        // allows to alias, and `self` an expanded decryption key.
        unsafe { asm_call!(unsafe extern "C" vpaes_decrypt(io, io, self)) }
    }

    /// Decrypts whole blocks in place in CBC mode, the first chained from
    /// `iv`.
    pub(crate) fn cbc_decrypt(&self, iv: &[u8; 16], blocks: &mut [[u8; 16]]) {
        // SAFETY: `self` is an expanded decryption key.
        unsafe { cbc(blocks, (self as *const Self).cast(), iv, 0) }
    }
}

unsafe fn cbc(blocks: &mut [[u8; 16]], key: *const u8, iv: &[u8; 16], enc: i32) {
    // The routine leaves the next IV here; CBC callers here start afresh.
    let mut ivec = *iv;
    let io = blocks.as_mut_ptr().cast::<u8>();
    // SAFETY: `blocks` is `size_of_val(blocks)` readable and writable bytes,
    // which aws-lc allows to alias, and the caller vouches for `key`. The
    // routine returns at once for zero bytes.
    unsafe {
        asm_call!(unsafe extern "C" vpaes_cbc_encrypt(
            io,
            io,
            size_of_val(blocks),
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

#[repr(C, align(16))]
#[derive(Clone)]
pub(crate) struct NeonTable([u64; 2]);

impl NeonTable {
    /// Precomputes for the GHASH key `h`, AES's encryption of the zero block.
    pub(crate) fn new(h: &[u8; 16]) -> Self {
        let h = u128::from_be_bytes(*h);
        let h = [(h >> 64) as u64, h as u64];
        let mut r = Self([0; 2]);
        // SAFETY: `r` is one `u128` of `Htable` and `h` two words. The
        // routine needs only NEON, which rind requires.
        unsafe { asm_call!(unsafe extern "C" gcm_init_neon(&mut r, &h)) };
        r
    }

    /// Folds whole blocks of `input` into the GHASH state `xi`, held in the
    /// byte order of a block.
    pub(crate) fn ghash(&self, xi: &mut [u8; 16], input: &[[u8; 16]]) {
        // aws-lc loads the first block before checking the length.
        if input.is_empty() {
            return;
        }
        // SAFETY: `input` is `size_of_val(input)` readable bytes, a multiple
        // of 16, and `self` a twisted key.
        unsafe {
            asm_call!(unsafe extern "C" gcm_ghash_neon(xi, self, input.as_ptr().cast(), size_of_val(input)))
        }
    }
}

```
-/

namespace rind.aarch64.symmetric
namespace low.aarch64.vpaes_armv8

abbrev Block := Std.Array U8 16#usize

def expand (d : Bool) (key : Slice U8) : Result (Key d) :=
  let kw := seqNat8ToSeqNat32LE (key.val.map (·.bv))
  match key.length with
  | 16 => ok ⟨.AES_128, kw⟩
  | 24 => ok ⟨.AES_192, kw⟩
  | 32 => ok ⟨.AES_256, kw⟩
  | _ => fail .panic

def VpaesKey.new := expand false
def VpaesDecKey.new := expand true

def VpaesKey.Insts.CoreCloneClone.clone (k : VpaesKey) := ok k

def VpaesKey.encrypt_block (k : VpaesKey) (b : Block) :=
  ok (storeBytes (aesEncrypt k.alg k.kw (loadBytes b.val)))

def VpaesDecKey.decrypt_block (k : VpaesDecKey) (b : Block) :=
  ok (storeBytes (aesDecrypt k.alg k.kw (loadBytes b.val)))

def blocksOut (bs : Slice Block) (f : Nat → Quad32) : Slice Block :=
  Slice.from ((List.range bs.length).map fun i => storeBytes (f i))
    (by rw [List.length_map, List.length_range]; exact Slice.length_ineq bs)

def atBlock (bs : Slice Block) (i : Nat) := loadBytes bs.val[i]!.val

def VpaesKey.ctr32 (k : VpaesKey) (iv : Block) (bs : Slice Block) :=
  ok (blocksOut bs fun i => atBlock bs i ^^^ aesEncrypt k.alg k.kw
    (reverseBytesQuad32 (inc32 (blockBE iv.val) i)))

def chain (k : VpaesKey) (iv : Block) (bs : Slice Block) : Nat → Quad32
  | 0 => loadBytes iv.val
  | i+1 => aesEncrypt k.alg k.kw (atBlock bs i ^^^ chain k iv bs i)

def VpaesKey.cbc_encrypt (k : VpaesKey) (iv : Block) (bs : Slice Block) :=
  ok (blocksOut bs fun i => chain k iv bs (i+1))

def VpaesDecKey.cbc_decrypt (k : VpaesDecKey) (iv : Block) (bs : Slice Block) :=
  ok (blocksOut bs fun i => aesDecrypt k.alg k.kw (atBlock bs i) ^^^
    if i = 0 then loadBytes iv.val else atBlock bs (i-1))

end low.aarch64.vpaes_armv8

namespace low.aarch64.ghash_neon_armv8

def NeonTable.new (h : Std.Array U8 16#usize) : Result NeonTable := ok (blockBE h.val)

def NeonTable.Insts.CoreCloneClone.clone (t : NeonTable) := ok t

/-- The empty call leaves xi unchanged. All other calls fold whole blocks. -/
def ghash (t : NeonTable) (xi : Quad32) (xs : List Quad32) : Quad32 :=
  match xs with
  | [] => xi
  | _ :: _ => rind.s2n.nistGhash t xi xs

end low.aarch64.ghash_neon_armv8
end rind.aarch64.symmetric
