module
public import Rind.GcmSpec
public import Rind.AesModesBytes
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd

/-!
# Incremental GCM between calls to the translated CTR and GHASH methods

Aeneas cannot yet carry the borrowed key through the mutable sealer or translate
its remaining slice chunking and finalization operations. The live borrow is
always Some until drop. Its key and nonce are captured by the methods below.
Byte lists model slice views, including the two writes of each saved-block pair.
Only an individual slice has to fit in usize. The lengths are natural numbers
with checked u64 addition, and the counter wraps modulo 2^32. Entry guards and
the public API are in the target's AeadDispatch. admin/prove checks the Rust
quoted here.

```rust
pub(crate) struct ZeroableBorrow<'a, T>(Option<&'a T>);

impl<'a, T> ZeroableBorrow<'a, T> {
    pub(crate) fn new(value: &'a T) -> Self {
        Self(Some(value))
    }

    pub(crate) fn get(&self) -> &'a T {
        self.0.expect("wiped only on drop")
    }
}

const MAX_LEN: u64 = (1 << 36) - 32;

const CHUNK_BLOCKS: usize = 192;

pub(crate) struct GcmSealer<'a> {
    key: ZeroableBorrow<'a, AesGcm>,
    nonce: [u8; 12],
    /// The counter of the next keystream block, which wraps to 0 only once
    /// the message reaches its limit and takes no more blocks.
    counter: u32,
    /// GHASH's state, in GCM's byte order.
    xi: [u8; 16],
    /// The block the message so far ends in, when it is not whole blocks:
    /// its ciphertext so far, then the keystream that has not been used.
    block: [u8; 16],
    aad_len: u64,
    len: u64,
}

impl<'a> GcmSealer<'a> {
    /// Starts sealing a message under `key` and `nonce`, after hashing
    /// `aad`'s pieces joined.
    ///
    /// Fails with [`Error::WrongLength`] if the AAD is 2^61 bytes or longer.
    pub(crate) fn new(key: &'a AesGcm, nonce: &[u8; 12], aad: &[&[u8]]) -> Result<Self, Error> {
        let (xi, aad_len) = hash_aad(key, aad)?;
        Ok(Self {
            key: ZeroableBorrow::new(key),
            nonce: *nonce,
            counter: 2,
            xi,
            block: [0; 16],
            aad_len,
            len: 0,
        })
    }

    /// Encrypts the next piece of the message in place.
    ///
    /// Fails with [`Error::WrongLength`], leaving `inout` unchanged, if the
    /// message would pass 2^36 - 32 bytes.
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "len % 16 < 16, so 16 - pos does not wrap"
    )]
    pub(crate) fn update(&mut self, inout: &mut [u8]) -> Result<(), Error> {
        let len = self
            .len
            .checked_add(inout.len() as u64)
            .filter(|&len| len <= MAX_LEN)
            .ok_or(Error::WrongLength)?;
        let _entry = Entry::new_secret();
        let key = self.key.get();

        // First, the rest of a block the last piece ended in.
        let pos = (self.len % 16) as usize;
        let (head, rest) = inout.split_at_mut(((16 - pos) % 16).min(inout.len()));
        xor_saved_block(head, &mut self.block, pos);
        if pos != 0 && pos + head.len() == 16 {
            key.ghash(&mut self.xi, &[self.block]);
        }

        let (blocks, tail) = rest.as_chunks_mut::<16>();
        for chunk in blocks.chunks_mut(CHUNK_BLOCKS) {
            self.counter = crypt_chunk(key, &self.nonce, self.counter, &mut self.xi, chunk);
        }

        // A partial block keeps the rest of its keystream for the next piece.
        if !tail.is_empty() {
            self.block = [0; 16];
            key.ctr(&self.nonce, self.counter, &mut self.block);
            self.counter = self.counter.wrapping_add(1);
            xor_saved_block(tail, &mut self.block, 0);
        }

        self.len = len;
        low::ct::public_slice(inout);
        Ok(())
    }

    /// The key's length in bytes, which names its algorithm.
    pub(crate) fn key_len(&self) -> usize {
        self.key.get().key_len()
    }

    /// Hashes the last partial block, padded, and the lengths, and returns
    /// the tag.
    pub(crate) fn finish(&mut self) -> [u8; 16] {
        let _entry = Entry::new_secret();
        let key = self.key.get();
        let pos = (self.len % 16) as usize;
        if pos != 0 {
            for stream in self.block.iter_mut().skip(pos) {
                *stream = 0;
            }
            key.ghash(&mut self.xi, &[self.block]);
        }
        let lengths = (u128::from(self.aad_len) << 67) | (u128::from(self.len) << 3);
        key.ghash(&mut self.xi, &[lengths.to_be_bytes()]);

        // The first counter block's keystream masks the hash.
        let mut tag = self.xi;
        key.ctr(&self.nonce, 1, &mut tag);
        low::ct::public_slice(&mut tag);
        tag
    }
}

/// XORs a piece with the saved stream and stores its ciphertext back in place.
#[inline(always)]
#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "the caller passes a slice ending within the 16-byte saved block"
)]
fn xor_saved_block(input: &mut [u8], block: &mut [u8; 16], offset: usize) {
    for (index, byte) in input.iter_mut().enumerate() {
        let stream = &mut block[offset + index];
        *byte ^= *stream;
        *stream = *byte;
    }
}

/// Runs one bounded CTR/GHASH chunk and returns the next counter.
#[inline(always)]
fn crypt_chunk(
    key: &AesGcm,
    nonce: &[u8; 12],
    counter: u32,
    xi: &mut [u8; 16],
    chunk: &mut [[u8; 16]],
) -> u32 {
    key.ctr(nonce, counter, chunk.as_flattened_mut());
    key.ghash(xi, chunk);
    counter.wrapping_add(chunk.len() as u32)
}

pub(super) fn hash_aad(key: &AesGcm, aad: &[&[u8]]) -> Result<([u8; 16], u64), Error> {
    let len = joined_len(aad)?;
    if len >= 1 << 61 {
        return Err(Error::WrongLength);
    }
    let _entry = Entry::new_secret();
    let mut xi = [0u8; 16];
    // The block the AAD so far ends in, when it is not whole blocks: `pos`
    // bytes, then zeroes.
    let mut block = [0u8; 16];
    let mut pos = 0;
    for piece in aad {
        let (head, rest) = piece.split_at(((16 - pos) % 16).min(piece.len()));
        block[pos..pos + head.len()].copy_from_slice(head);
        pos += head.len();
        if pos == 16 {
            key.ghash(&mut xi, &[block]);
            pos = 0;
        }

        let (blocks, tail) = rest.as_chunks::<16>();
        key.ghash(&mut xi, blocks);
        if !tail.is_empty() {
            block = [0; 16];
            block[..tail.len()].copy_from_slice(tail);
            pos = tail.len();
        }
    }
    if pos != 0 {
        key.ghash(&mut xi, &[block]);
    }
    Ok((xi, len))
}

pub(super) fn joined_len(pieces: &[&[u8]]) -> Result<u64, Error> {
    pieces
        .iter()
        .try_fold(0u64, |len, piece| len.checked_add(piece.len() as u64))
        .ok_or(Error::WrongLength)
}

```
-/

namespace rind.gcm

abbrev Block := Std.Array U8 16#usize
abbrev Bytes := List U8

/-- The two borrowed methods, applied only to contiguous, representable slices. -/
structure Methods where
  ctr : Nat → Bytes → Result Bytes
  ghash : Block → Bytes → Result Block

/-- Reconstitute the two slice views at the translation boundary. A truncated
or oversized view fails, so a proof must establish alignment and bounds. -/
def methods (ctr : U32 → Slice U8 → Result (Slice U8))
    (ghash : Block → Slice Block → Result Block) : Methods where
  ctr c input := do
    if h : input.length ≤ Usize.max then
      let out ← ctr ⟨BitVec.ofNat 32 c⟩ (Slice.from input h)
      ok out.val
    else fail .panic
  ghash xi input := do
    if h : input.length ≤ Usize.max then
      let (blocks, tail) ← core.slice.Slice.as_chunks 16#usize (Slice.from input h)
      if tail.val = [] then ghash xi blocks else fail .panic
    else fail .panic

/-- Mutable state of the block loop. The block is live only between boundaries. -/
structure Cursor where
  counter : Nat
  xi : Block
  block : Bytes

/-- Lengths are updated once per successful call, outside the loop. -/
structure State where
  cursor : Cursor
  aadLen : Nat
  len : Nat

def zeros : Bytes := List.replicate 16 0#u8

def pad (tail : Bytes) : Bytes := tail ++ List.replicate (16 - tail.length) 0#u8

/-- Hash the complete AAD blocks, then its padded tail if present: `hash_aad`
of one piece. More than one is not modelled. -/
def start (k : Methods) (aad : Bytes) : Result State := do
  let n := 16 * (aad.length / 16)
  let xi ← k.ghash (Std.Array.repeat 16#usize 0#u8) (aad.take n)
  let tail := aad.drop n
  let xi ← if tail = [] then ok xi else k.ghash xi (pad tail)
  ok ⟨⟨2, xi, zeros⟩, aad.length, 0⟩

/-- Both the input bytes and the corresponding stream bytes receive this XOR. -/
def xorBytes (input stream : Bytes) : Bytes :=
  List.zipWith (fun a b => ⟨a.bv ^^^ b.bv⟩) input stream

/-- One iteration per group of up to 192 blocks. Only the final, short tail
saves unused stream bytes. -/
def groups (k : Methods) (s : Cursor) (input : Bytes) : Result (Cursor × Bytes) := do
  if _h : 16 ≤ input.length then
    let blocks := min 192 (input.length / 16)
    let n := 16 * blocks
    let out ← k.ctr s.counter (input.take n)
    let xi ← k.ghash s.xi out
    let (next, rest) ← groups k ⟨(s.counter + blocks) % 2^32, xi, s.block⟩ (input.drop n)
    ok (next, out ++ rest)
  else if input = [] then ok (s, [])
  else
    let stream ← k.ctr s.counter zeros
    let out := xorBytes input stream
    ok (⟨(s.counter + 1) % 2^32, s.xi, out ++ stream.drop input.length⟩, out)
termination_by input.length
decreasing_by simp; omega

/-- Use the saved keystream before starting new blocks. -/
def piece (k : Methods) (s : Cursor) (pos : Nat) (input : Bytes) : Result (Cursor × Bytes) := do
  let n := min ((16 - pos) % 16) input.length
  let head := input.take n
  let out := xorBytes head (s.block.drop pos)
  let block := s.block.take pos ++ out ++ s.block.drop (pos + head.length)
  let xi ← if pos ≠ 0 ∧ pos + head.length = 16 then k.ghash s.xi block else ok s.xi
  let (next, rest) ← groups k { s with xi, block } (input.drop n)
  ok (next, out ++ rest)

def limit : Nat := 2^36 - 32

/-- The checked addition and filter run before either mutable argument changes. -/
def accepted (s : State) (n : Nat) : Prop := s.len + n < 2^64 ∧ s.len + n ≤ limit

instance (s : State) (n : Nat) : Decidable (accepted s n) := by unfold accepted; infer_instance

/-- Big-endian bit lengths from the two byte counts. -/
def lengths (a m : Nat) : Block :=
  core.num.U128.to_be_bytes ⟨(BitVec.ofNat 128 a <<< 67) ||| (BitVec.ofNat 128 m <<< 3)⟩

/-- Pad once, hash the lengths, and mask the hash with counter one. -/
def finish (k : Methods) (s : State) : Result Bytes := do
  let pos := s.len % 16
  let xi ← if pos ≠ 0 then k.ghash s.cursor.xi (pad (s.cursor.block.take pos)) else ok s.cursor.xi
  let xi ← k.ghash xi (lengths s.aadLen s.len).val
  k.ctr 1 xi.val

end rind.gcm
