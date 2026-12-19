module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2Avx512.Rounds
public import Rind.Argon2Avx512.Shuffles
public import Rind.Argon2.Lines
@[expose] public section
open Aeneas Aeneas.Std Result rind.simd
open rind.argon2avx512.low.x86_64.argon2_avx512_impl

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


@[expose] public section
open Aeneas Aeneas.Std Result rind.simd

namespace Rind.Argon2.Avx512
open rind.argon2 rind.argon2.low.generic.argon2
open rind.argon2avx512.low.x86_64.argon2_avx512_impl

private theorem unpack (b : Argon2Block) (i j : Nat) (hi : i < 16) (hj : j < 8) :
    lane64x8 (load b).val[i]! j = b.val[8 * i + j]!.bv := by
  rw [load, Array.make_val, getElem!_pos _ _ (by simp; omega), List.getElem_ofFn, lane_of _ hj]

private theorem store_load (b : Argon2Block) : store (load b) = b := by
  apply Std.Array.ext
  rw [store, Array.make_val]
  apply List.ext_getElem (by simp)
  intro i hi hi'
  have : i < 128 := by simpa using hi'
  rw [List.getElem_ofFn, unpack _ _ _ (by omega) (by omega), ← getElem!_pos b.val i hi']
  simp only [show 8 * (i / 8) + i % 8 = i by omega]

private theorem load_xor (x y : Argon2Block) :
    xor (load x) (load y) = load (low.argon2Xor x y) := by
  apply Std.Array.ext
  rw [xor, Array.make_val]
  apply List.ext_getElem (by simp)
  intro i hi hi'
  have h : i < 16 := by simpa using hi'
  rw [List.getElem_zipWith, ← getElem!_pos (load x).val, ← getElem!_pos (load y).val,
    ← getElem!_pos (load _).val]
  apply lanes_eq
  intro j hj
  rw [lane_xor, unpack _ _ _ h hj, unpack _ _ _ h hj, unpack _ _ _ h hj, low.argon2Xor,
    Array.make_val, getElem!_pos x.val _ (by simp; omega), getElem!_pos y.val _ (by simp; omega),
    getElem!_pos _ _ (by simp; omega), List.getElem_zipWith]
  rfl

private theorem load_rows (b : Argon2Block) :
    load b = consecutive (rows (row b 0) (row b 1) (row b 2) (row b 3))
      (rows (row b 4) (row b 5) (row b 6) (row b 7)) := by
  simp (disch := decide) only [rows, row_word]
  rfl

private theorem load_columns (b : Argon2Block) :
    load b = alternating (columns (column b 0) (column b 1) (column b 2) (column b 3))
      (columns (column b 4) (column b 5) (column b 6) (column b 7)) := by
  simp (disch := decide) only [columns, column_word]
  rfl

private theorem allRows (b : Argon2Block) :
    twice round1 (load b) = ok (load ((List.range 8).foldl rowStep b)) := by
  simp (disch := decide) only [twice, load_rows, rows_permute]
  apply row_rounds

private theorem allColumns (b : Argon2Block) :
    twice round2 (load b) = ok (load ((List.range 8).foldl columnStep b)) := by
  simp (disch := decide) only [twice, load_columns, columns_permute]
  apply column_rounds

/-- Both output modes of the complete AVX-512F kernel implement RFC 9106 §3.5. -/
theorem compress_spec (x y : Argon2Block) (out : Option Argon2Block) :
    compress x y out = ok (match out with
      | none => blockG x y
      | some old => low.argon2Xor old (blockG x y)) := by
  simp only [compress, load_xor, allRows, allColumns, bind_ok]
  cases out with
  | none => simp only [load_xor, store_load]; rfl
  | some old =>
    simp only [load_xor, store_load]
    rw [xor_swap _ _ old]
    rfl

end Rind.Argon2.Avx512
