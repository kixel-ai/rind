module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2Avx2.Permutation
public import Rind.Argon2.BlockSpec
@[expose] public section
open Aeneas Aeneas.Std Result rind.simd

/-!
The raw pointer driver sees 32 aligned vectors per block. Each row chunk
and each strided column group owns eight distinct registers. Model the
four disjoint calls in each loop, scattering their results before the
next loop. Only Xor reads the destination.

```rust
fn compress_avx2(x: &Argon2Block, y: &Argon2Block, out: Argon2Out<'_>) {
    // SAFETY: `i` is below 32, so the 32 bytes read lie in the block, whose
    // 64-byte alignment aligns them.
    let load = |block: *const Argon2Block, i: usize| unsafe {
        _mm256_load_si256(block.cast::<__m256i>().add(i))
    };
    let (out, xor) = match out {
        Argon2Out::Set(out) => (out.as_mut_ptr(), false),
        Argon2Out::Xor(out) => (core::ptr::from_mut(out), true),
    };

    // Built without zeroing first: every vector is written before it is read.
    let mut state: [__m256i; 32] =
        core::array::from_fn(|i| _mm256_xor_si256(load(x, i), load(y, i)));
    // Only an `Xor` block is read, and it holds a whole initialized block.
    #[expect(clippy::indexing_slicing, reason = "from_fn's i < 32 = state.len()")]
    let r: [__m256i; 32] = core::array::from_fn(|i| match xor {
        true => _mm256_xor_si256(state[i], load(out, i)),
        false => state[i],
    });

    // Each eight vectors hold two rows.
    for rows in state.as_chunks_mut::<8>().0 {
        let [a0, b0, c0, d0, a1, b1, c1, d1] = rows.each_mut();
        round_rows(a0, a1, b0, b1, c0, c1, d0, d1);
    }
    for i in 0..4 {
        let [a0, a1, b0, b1, c0, c1, d0, d1] = columns(&mut state, i);
        round_columns(a0, a1, b0, b1, c0, c1, d0, d1);
    }

    for (i, (state, r)) in state.iter().zip(r).enumerate() {
        let word = _mm256_xor_si256(*state, r);
        // SAFETY: as `load`, writing.
        unsafe { _mm256_store_si256(out.cast::<__m256i>().add(i), word) };
    }
}

fn columns(state: &mut [__m256i; 32], i: usize) -> [&mut __m256i; 8] {
    let mut picked = state.iter_mut().skip(i).step_by(4);
    core::array::from_fn(|_| {
        picked
            .next()
            .expect("every fourth of 32 vectors from i < 4 is eight")
    })
}

```
-/

namespace Rind.Argon2.Avx2
open rind.argon2.low.generic.argon2

abbrev Vectors := Fin 32 → BitVec 256

def load (b : Argon2Block) : Vectors := fun i =>
  let j := 4 * i.val
  pack b.val[j]! b.val[j + 1]! b.val[j + 2]! b.val[j + 3]!

def store (v : Vectors) : Argon2Block :=
  Std.Array.make 128#usize (List.ofFn fun i : Fin 128 =>
    ⟨lane64x4 (v ⟨i.val / 4, by omega⟩) (i.val % 4)⟩) (by rw [List.length_ofFn]; rfl)

def readRows (v : Vectors) (i : Fin 4) : Registers :=
  let atRow (j : Fin 8) := v ⟨8 * i.val + j.val, by omega⟩
  (atRow 0, atRow 4, atRow 1, atRow 5, atRow 2, atRow 6, atRow 3, atRow 7)

def writeRows (groups : Fin 4 → Registers) : Vectors := fun i =>
  let (a, e, b, f, c, g, d, h) := groups ⟨i.val / 8, by omega⟩
  [a, b, c, d, e, f, g, h][i.val % 8]!

def readColumns (v : Vectors) (i : Fin 4) : Registers :=
  let atColumn (j : Fin 8) := v ⟨i.val + 4 * j.val, by omega⟩
  (atColumn 0, atColumn 1, atColumn 2, atColumn 3, atColumn 4, atColumn 5, atColumn 6, atColumn 7)

def writeColumns (groups : Fin 4 → Registers) : Vectors := fun i =>
  let (a, e, b, f, c, g, d, h) := groups ⟨i.val % 4, by omega⟩
  [a, e, b, f, c, g, d, h][i.val / 4]!

def four (f : Fin 4 → Result Registers) : Result (Fin 4 → Registers) := do
  let a ← f 0
  let b ← f 1
  let c ← f 2
  let d ← f 3
  ok (fun i => [a, b, c, d][i.val]!)

def compress (x y : Argon2Block) (out : Option Argon2Block) : Result Argon2Block := do
  let state := fun i => load x i ^^^ load y i
  let r := fun i => match out with
    | some old => state i ^^^ load old i
    | none => state i
  let rows ← four fun i => runRows (readRows state i)
  let columns ← four fun i => runColumns (readColumns (writeRows rows) i)
  ok (store fun i => writeColumns columns i ^^^ r i)

end Rind.Argon2.Avx2
