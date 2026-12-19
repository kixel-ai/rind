module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2Avx512.Rounds
public import Rind.Argon2.BlockSpec
@[expose] public section
open Aeneas Aeneas.Std Result rind.simd
open rind.argon2avx512.low.x86_64.argon2_avx512

/-!
Each aligned load or store moves eight words. The array indices and updates
inside both round functions are part of the extraction.

```rust
pub(crate) unsafe fn compress(x: &Argon2Block, y: &Argon2Block, out: Argon2Out<'_>) {
    // SAFETY: `i` is below 16, so the 64 bytes read lie in the block, whose
    // 64-byte alignment aligns them.
    let load = |block: *const Argon2Block, i: usize| unsafe {
        _mm512_load_si512(block.cast::<__m512i>().add(i))
    };
    let (out, xor) = match out {
        Argon2Out::Set(out) => (out.as_mut_ptr(), false),
        Argon2Out::Xor(out) => (core::ptr::from_mut(out), true),
    };

    let mut state: [__m512i; 16] =
        core::array::from_fn(|i| _mm512_xor_si512(load(x, i), load(y, i)));
    // Only an `Xor` block is read, and it holds a whole initialized block.
    let r: [__m512i; 16] = core::array::from_fn(|i| match xor {
        true => _mm512_xor_si512(state[i], load(out, i)),
        false => state[i],
    });

    for i in 0..2 {
        round1(&mut state, i);
    }
    for i in 0..2 {
        round2(&mut state, i);
    }

    for i in 0..16 {
        let word = _mm512_xor_si512(state[i], r[i]);
        // SAFETY: as `load`, writing.
        unsafe { _mm512_store_si512(out.cast::<__m512i>().add(i), word) };
    }
}

```
-/

namespace Rind.Argon2.Avx512
open rind.argon2.low.generic.argon2

def load (b : Argon2Block) : Vectors :=
  Std.Array.make 16#usize (List.ofFn fun i : Fin 16 =>
    ofLanes64x8 fun j => b.val[8 * i.val + j]!.bv)

def store (v : Vectors) : Argon2Block :=
  Std.Array.make 128#usize (List.ofFn fun i : Fin 128 =>
    ⟨lane64x8 v.val[i.val / 8]! (i.val % 8)⟩) (by rw [List.length_ofFn]; rfl)

def xor (x y : Vectors) : Vectors :=
  Std.Array.make 16#usize (List.zipWith (· ^^^ ·) x.val y.val) (by simp)

def twice (round : Vectors → Usize → Result Vectors) (v : Vectors) := do
  let v ← round v 0#usize
  round v 1#usize

def compress (x y : Argon2Block) (out : Option Argon2Block) : Result Argon2Block := do
  let state := xor (load x) (load y)
  let r := match out with
    | some old => xor state (load old)
    | none => state
  let state ← twice round1 state
  let state ← twice round2 state
  ok (store (xor state r))

end Rind.Argon2.Avx512
