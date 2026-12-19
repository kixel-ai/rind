-- Copyright (c) 2019, Google Inc.
-- SPDX-License-Identifier: ISC

module
public import Rind.X86_64.AesOps.Funs
public import Rind.GhashSpec
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-!
# The SSE2 CBC loops

Aeneas cannot translate the mutable iterators and zip. Indexing instead
slows down portable encryption and short SSE2 decryption. Only the
iteration and chaining are modelled here. The packing, rounds and
unpacking are the translated Rust. See `UPSTREAM.md`, “Aeneas cannot translate several kinds of Rust”.

```rust
    pub(crate) fn cbc_encrypt_blocks(&self, iv: &[u8; 16], blocks: &mut [[u8; 16]]) {
        let mut prev = *iv;
        for block in blocks {
            for (b, p) in block.iter_mut().zip(prev) {
                *b ^= p;
            }
            let block = core::slice::from_mut(block);
            let mut batch = to_batch(block);
            self.encrypt_batch(&mut batch);
            from_batch(block, &batch);
            prev = block[0];
        }
    }

    pub(crate) fn cbc_decrypt_blocks(&self, iv: &[u8; 16], blocks: &mut [[u8; 16]]) {
        let mut prev = *iv;
        for chunk in blocks.chunks_mut(BATCH_SIZE) {
            // Copy the ciphertext, which the next block chains from, before
            // decrypting in place.
            let mut copy = [[0u8; 16]; BATCH_SIZE];
            copy[..chunk.len()].copy_from_slice(chunk);

            let mut batch = to_batch(chunk);
            self.decrypt_batch(&mut batch);
            from_batch(chunk, &batch);

            for (block, ct) in chunk.iter_mut().zip(&copy) {
                for (b, p) in block.iter_mut().zip(prev) {
                    *b ^= p;
                }
                prev = *ct;
            }
        }
    }

```
-/

namespace rind.x86_64.low.x86_64.aes_nohw

/-- Both operands of the inner zip have length 16. -/
def xorBlock (a b : Std.Array U8 16#usize) : Std.Array U8 16#usize :=
  Std.Array.from (List.zipWith (· ^^^ ·) a.val b.val) (by simp)

/-- The slice iterator consumes a whole block each step. The zip spans
both 16-byte arrays, and the ciphertext becomes the next IV. -/
def Schedule.cbcEncryptBlocks (s : Schedule) (prev : Std.Array U8 16#usize) :
    List (Std.Array U8 16#usize) → Result (List (Std.Array U8 16#usize))
  | [] => ok []
  | block :: rest => do
    let one := Slice.from [xorBlock block prev] (by simp; scalar_tac)
    let batch ← to_batch one
    let batch ← s.encrypt_batch batch
    let out ← from_batch one batch
    let ct ← Slice.index_usize out 0#usize
    let tail ← s.cbcEncryptBlocks ct rest
    ok (ct :: tail)

/-- The in-place write-back of CBC encryption. -/
def Schedule.cbc_encrypt_blocks (s : Schedule) (iv : Std.Array U8 16#usize) (blocks : Slice (Std.Array U8 16#usize)) :
    Result (Slice (Std.Array U8 16#usize)) := do
  let out ← s.cbcEncryptBlocks iv blocks.val
  if h : out.length ≤ Usize.max then ok (Slice.from out h) else fail .panic

/-- The immutable input chunk is the saved ciphertext. Only its live
prefix is read by the zip. The next chunk starts from its last block. -/
def Schedule.cbcDecryptChunks (s : Schedule) (prev : Std.Array U8 16#usize) :
    List (List (Std.Array U8 16#usize)) → Result (List (Std.Array U8 16#usize))
  | [] => ok []
  | copy :: rest => do
    if h : copy.length ≤ Usize.max then
      let chunk := Slice.from copy h
      let batch ← to_batch chunk
      let batch ← s.decrypt_batch batch
      let out ← from_batch chunk batch
      let plain := List.zipWith xorBlock out.val (prev :: copy)
      let tail ← s.cbcDecryptChunks (copy.getLast?.getD prev) rest
      ok (plain ++ tail)
    else fail .panic

/-- `chunks_mut` includes a final partial batch, if any. -/
def Schedule.cbc_decrypt_blocks (s : Schedule) (iv : Std.Array U8 16#usize)
    (blocks : Slice (Std.Array U8 16#usize)) : Result (Slice (Std.Array U8 16#usize)) := do
  let out ← s.cbcDecryptChunks iv (rind.vale.chunksUpTo word.BATCH_SIZE.val blocks.val)
  if h : out.length ≤ Usize.max then ok (Slice.from out h) else fail .panic

end rind.x86_64.low.x86_64.aes_nohw
