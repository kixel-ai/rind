module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2.Funs
@[expose] public section
open Aeneas Aeneas.Std Result

/-!
Only the output loop needs a model because Set writes through a raw
pointer into a MaybeUninit block. Both arms write each word once. The
inputs and permutation use the extracted functions.

```rust
pub(crate) fn argon2_compress(x: &Argon2Block, y: &Argon2Block, out: Argon2Out<'_>) {
    let r = xor_blocks(x, y);
    let mut q = r.clone();
    permute_block(&mut q);

    match out {
        // Written word by word rather than moved in whole, which would copy
        // the block once more.
        Argon2Out::Set(out) => {
            let out = out.as_mut_ptr().cast::<u64>();
            for i in 0..128 {
                // SAFETY: the block is 128 words, any of which may be written.
                unsafe { out.add(i).write(q.0[i] ^ r.0[i]) };
            }
        }
        Argon2Out::Xor(out) => {
            for i in 0..128 {
                out.0[i] ^= q.0[i] ^ r.0[i];
            }
        }
    }
}

```
-/

namespace Rind.Argon2
open rind.argon2.low.generic.argon2

/-- No old block for Set, the initialized destination for Xor. -/
def scalarCompress (x y : Argon2Block) (out : Option Argon2Block) : Result Argon2Block := do
  let r ← xor_blocks x y
  let q ← permute_block r
  ok (Std.Array.make 128#usize (List.ofFn fun i : Fin 128 =>
    let w := q.val[i.val]! ^^^ r.val[i.val]!
    match out with
    | none => w
    | some old => old.val[i.val]! ^^^ w) (by rw [List.length_ofFn]; rfl))

end Rind.Argon2
