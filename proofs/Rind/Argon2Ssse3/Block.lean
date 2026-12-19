module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2Ssse3.Round
public import Rind.Argon2.Lines
@[expose] public section
open Aeneas Aeneas.Std Result rind.simd
open rind.argon2ssse3.low.x86_64.argon2_ssse3_impl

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


@[expose] public section
open Aeneas Aeneas.Std Result rind.Loop rind.simd

namespace Rind.Argon2.Ssse3
open Pairs
open rind.argon2 rind.argon2.low.generic.argon2
open rind.argon2ssse3.low.x86_64.argon2_ssse3_impl

private theorem load_pair (b : Argon2Block) (i : Nat) (hi : i < 64) :
    (load b).val[i]! = pair b.val[2 * i]! b.val[2 * i + 1]! := by
  rw [load, Array.make_val, getElem!_pos _ _ (by simp; omega), List.getElem_ofFn]

private theorem store_load (b : Argon2Block) : store (load b) = b := by
  apply Std.Array.ext
  rw [store, Array.make_val]
  apply List.ext_getElem (by simp)
  intro i hi' hb
  have h : i < 128 := by simpa using hb
  rw [List.getElem_ofFn, load_pair _ _ (by omega), ← getElem!_pos b.val i hb, pair]
  by_cases he : i % 2 = 0
  · rw [he, lo, show 2 * (i / 2) = i by omega]
  · rw [show i % 2 = 1 by omega, hi, show 2 * (i / 2) + 1 = i by omega]

private theorem load_xor (x y : Argon2Block) :
    xor (load x) (load y) = load (low.argon2Xor x y) := by
  apply Std.Array.ext
  rw [xor, Array.make_val]
  apply List.ext_getElem (by simp)
  intro i hi hi'
  have h : i < 64 := by simpa using hi'
  rw [List.getElem_zipWith, ← getElem!_pos (load x).val, ← getElem!_pos (load y).val,
    ← getElem!_pos (load _).val, load_pair _ i h, load_pair _ i h, load_pair _ i h, xor_pair]
  have word (j : Nat) (hj : j < 128) :
      (low.argon2Xor x y).val[j]! = x.val[j]! ^^^ y.val[j]! := by
    rw [low.argon2Xor, Array.make_val, getElem!_pos _ _ (by simp; omega),
      List.getElem_zipWith, ← getElem!_pos x.val, ← getElem!_pos y.val]
  rw [word _ (by omega), word _ (by omega)]

private theorem rows_val {i j : Nat} (hi : i < 8) (hj : j < 8) :
    (rows i j).val = 8 * i + j := by
  rw [rows, UScalar.val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h] <;> omega

private theorem rows_read (b : Argon2Block) (i j : Nat) (hi : i < 8) (hj : j < 8) :
    (load b).val[(rows i j).val]! = pairAt (row b i) j := by
  rw [rows_val hi hj, load_pair _ _ (by omega), pairAt, row_word _ _ _ (by omega),
    row_word _ _ _ (by omega), show 2 * (8 * i + j) = 16 * i + 2 * j by omega, Nat.add_assoc]

private theorem columns_read (b : Argon2Block) (i j : Nat) (hi : i < 8) (hj : j < 8) :
    (load b).val[(columns i j).val]! = pairAt (column b i) j := by
  rw [show columns i j = rows j i from rfl, rows_val hj hi, load_pair _ _ (by omega),
    pairAt, column_word _ _ _ (by omega), column_word _ _ _ (by omega)]
  congr 2 <;> omega

/-- A pair changes exactly when the current round owns it. -/
private theorem scatter_at (v : Vectors) (p : Nat → Usize) (s : State)
    (i j : Nat) (hi : i < 64) (hj : j < 8) (same : Prop) [Decidable same]
    (he : ∀ k < 8, (p k).val = i ↔ same ∧ k = j) :
    (scatter v p s).val[i]! = if same then pairAt s j else v.val[i]! := by
  suffices ∀ n ≤ 8, ((List.range n).foldl (fun w k => w.set (p k) (pairAt s k)) v).val[i]! =
      if same ∧ j < n then pairAt s j else v.val[i]! by simpa [scatter, hj] using this 8 le_rfl
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro h
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Array.set_val_eq]
    by_cases hn : (p n).val = i
    · obtain ⟨hs, rfl⟩ := (he n (by omega)).mp hn
      rw [hn, getElem!_set_self _ _ _ (by simp; omega), ite_eq_left ⟨hs, by omega⟩]
    · rw [getElem!_set_ne _ _ _ _ hn, ih (by omega)]
      rw [he n (by omega)] at hn
      by_cases hs : same
      · have hne : n ≠ j := fun e => hn ⟨hs, e⟩
        simp only [show j < n + 1 ↔ j < n by omega]
      · simp [hs]

private theorem vectors_eq {v w : Vectors} (h : ∀ i < 64, v.val[i]! = w.val[i]!) : v = w := by
  apply Std.Array.ext
  apply List.ext_getElem (by simp)
  intro i hi hi'
  rw [← getElem!_pos v.val i hi, ← getElem!_pos w.val i hi']
  exact h i (by simpa using hi)

private theorem phase_spec (pick : Nat → Nat → Usize) (readLine : Argon2Block → Nat → State)
    (stepLine : Argon2Block → Nat → Argon2Block)
    (read : ∀ b i j, i < 8 → j < 8 → (load b).val[(pick i j).val]! = pairAt (readLine b i) j)
    (step : ∀ b r i, r < 8 → readLine (stepLine b i) r =
      if i = r then permute (readLine b r) else readLine b r)
    (bound : ∀ i j, i < 8 → j < 8 → (pick i j).val < 64)
    (cover : ∀ k < 64, ∃ r < 8, ∃ j < 8, (pick r j).val = k)
    (inj : ∀ i j r k, i < 8 → j < 8 → r < 8 → k < 8 →
      ((pick i j).val = (pick r k).val ↔ i = r ∧ j = k)) (b : Argon2Block) :
    phase pick (load b) = ok (load ((List.range 8).foldl stepLine b)) := by
  have one (x : Argon2Block) (i : Nat) (hi : i < 8) :
      ssse3_round (load x) (indices (pick i)) = ok (load (stepLine x i)) := by
    rw [round_spec _ _ (readLine x i) (fun j hj => bound _ _ hi hj) (fun j hj => read _ _ _ hi hj)]
    apply congrArg ok
    apply vectors_eq
    intro k hk
    obtain ⟨r, hr, j, hj, rfl⟩ := cover k hk
    rw [scatter_at (load x) (pick i) (permute (readLine x i)) _ j hk hj (i = r)
      (fun m hm => inj i m r j hi hm hr hj), read x _ _ hr hj, read (stepLine x i) _ _ hr hj,
      step x r i hr]
    split
    · subst i; rfl
    · rfl
  suffices ∀ n ≤ 8, (List.range n).foldlM (fun w i => ssse3_round w (indices (pick i))) (load b) =
      ok (load ((List.range n).foldl stepLine b)) from this 8 le_rfl
  intro n
  induction n with
  | zero => intro; rfl
  | succ n ih =>
    intro h
    simp only [List.range_succ, List.foldlM_append, ih (by omega), bind_tc_ok,
      List.foldlM_cons, one _ n (by omega), List.foldlM_nil, pure_tc_eq, List.foldl_append,
      List.foldl_cons, List.foldl_nil]

private theorem allRows (b : Argon2Block) :
    phase rows (load b) = ok (load ((List.range 8).foldl rowStep b)) := by
  apply phase_spec rows row rowStep rows_read row_update _ _ _ b
  · intro i j hi hj
    rw [rows_val hi hj]
    omega
  · intro k hk
    refine ⟨k / 8, by omega, k % 8, by omega, ?_⟩
    rw [rows_val (by omega) (by omega)]
    omega
  · intro i j r k hi hj hr hk
    rw [rows_val hi hj, rows_val hr hk]
    omega

private theorem allColumns (b : Argon2Block) :
    phase columns (load b) = ok (load ((List.range 8).foldl columnStep b)) := by
  apply phase_spec columns column columnStep columns_read column_update _ _ _ b
  · intro i j hi hj
    rw [show columns i j = rows j i from rfl, rows_val hj hi]
    omega
  · intro k hk
    refine ⟨k % 8, by omega, k / 8, by omega, ?_⟩
    rw [show columns (k % 8) (k / 8) = rows (k / 8) (k % 8) from rfl, rows_val (by omega) (by omega)]
    omega
  · intro i j r k hi hj hr hk
    rw [show columns i j = rows j i from rfl, show columns r k = rows k r from rfl,
      rows_val hj hi, rows_val hk hr]
    omega

/-- Both output modes of the complete SSSE3 kernel implement RFC 9106 §3.5. -/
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

end Rind.Argon2.Ssse3
