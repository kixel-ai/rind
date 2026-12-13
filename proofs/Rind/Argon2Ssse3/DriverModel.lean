module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2Ssse3.Round
public import Rind.Argon2.BlockSpec
@[expose] public section
open Aeneas Aeneas.Std Result rind.simd
open rind.argon2ssse3.low.x86_64.argon2_ssse3

/-!
Each aligned load or store moves one pair. Only Xor loads the old
destination. Both loops call the extracted round on the whole array.

```rust
pub(crate) unsafe fn compress(x: &Argon2Block, y: &Argon2Block, out: Argon2Out<'_>) {
    // SAFETY: `i` is below 64, so the 16 bytes read lie in the block, whose
    // 64-byte alignment aligns them.
    let load = |block: *const Argon2Block, i: usize| unsafe {
        _mm_load_si128(block.cast::<__m128i>().add(i))
    };
    let (out, xor) = match out {
        Argon2Out::Set(out) => (out.as_mut_ptr(), false),
        Argon2Out::Xor(out) => (core::ptr::from_mut(out), true),
    };

    let mut state: [__m128i; 64] = core::array::from_fn(|i| _mm_xor_si128(load(x, i), load(y, i)));
    // Only an `Xor` block is read, and it holds a whole initialized block.
    let r: [__m128i; 64] = core::array::from_fn(|i| match xor {
        true => _mm_xor_si128(state[i], load(out, i)),
        false => state[i],
    });

    for i in 0..8 {
        let b = 8 * i;
        ssse3_round(
            &mut state,
            [b, b + 1, b + 2, b + 3, b + 4, b + 5, b + 6, b + 7],
        );
    }
    for i in 0..8 {
        ssse3_round(
            &mut state,
            [i, 8 + i, 16 + i, 24 + i, 32 + i, 40 + i, 48 + i, 56 + i],
        );
    }

    for i in 0..64 {
        let word = _mm_xor_si128(state[i], r[i]);
        // SAFETY: as `load`, writing.
        unsafe { _mm_store_si128(out.cast::<__m128i>().add(i), word) };
    }
}

```
-/

namespace Rind.Argon2.Ssse3
open Pairs
open rind.argon2.low.generic.argon2

def load (b : Argon2Block) : Vectors :=
  Std.Array.make 64#usize (List.ofFn fun i : Fin 64 =>
    pair b.val[2 * i.val]! b.val[2 * i.val + 1]!)

def store (v : Vectors) : Argon2Block :=
  Std.Array.make 128#usize (List.ofFn fun i : Fin 128 =>
    ⟨lane64 v.val[i.val / 2]! (i.val % 2)⟩) (by rw [List.length_ofFn]; rfl)

def xor (x y : Vectors) : Vectors :=
  Std.Array.make 64#usize (List.zipWith (· ^^^ ·) x.val y.val) (by simp)

def rows (i j : Nat) : Usize := ⟨BitVec.ofNat _ (8 * i + j)⟩
def columns (i j : Nat) : Usize := ⟨BitVec.ofNat _ (8 * j + i)⟩

def phase (pick : Nat → Nat → Usize) (v : Vectors) :=
  (List.range 8).foldlM (fun w i => ssse3_round w (indices (pick i))) v

def compress (x y : Argon2Block) (out : Option Argon2Block) : Result Argon2Block := do
  let state := xor (load x) (load y)
  let r := match out with
    | some old => xor state (load old)
    | none => state
  let state ← phase rows state
  let state ← phase columns state
  ok (store (xor state r))

end Rind.Argon2.Ssse3
