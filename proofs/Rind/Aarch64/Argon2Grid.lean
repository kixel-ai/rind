module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Aarch64.Argon2Stores
@[expose] public section

open VG VG.AArch64 Rind.AArch64.Argon2 rind.aarch64.asm
open Aeneas.Std Rind.Argon2 rind.argon2 rind.argon2.low.generic.argon2
namespace rind.aarch64.argon2

local notation "W" => BitVec 64
local notation "Line" => Rind.Argon2.State

def step (rows : Bool) (i : Nat) := if rows then 256*i else 32*i
def slot (rows : Bool) (i j : Nat) := if rows then 32*i+j else 4*i + 16*(j/4) + j%4
def ptr (p : Addr) (rows : Bool) (i : Nat) := p + BitVec.ofNat 64 (step rows i)
def wordAt (m : Mem) (a : Addr) (i : Nat) : W := source m a (8*i)
def cell (b : Argon2Block) (i : Nat) := b.val[i]!.bv

def Has (m : Mem) (a : Addr) (b : Argon2Block) := ∀ i < 128, wordAt m a i = cell b i

def Done (m : Mem) (a : Addr) (rows : Bool) (n : Nat) (b : Argon2Block) :=
  ∀ i < n, ∀ j < 32, wordAt m a (slot rows i j) = cell b (slot rows i j)

theorem complete {m a rows b} (h : Done m a rows 4 b) : Has m a b := by
  intro i hi
  cases rows
  · have e : i = slot false (i%16/4) (4*(i/16)+i%4) := by simp [slot]; omega
    conv => lhs; arg 3; rw [e]
    conv => rhs; arg 2; rw [e]
    exact h _ (by omega) _ (by omega)
  · simpa [slot, Nat.div_add_mod] using h (i/32) (by omega) (i%32) (by omega)

theorem slot_lt (rows : Bool) {i j : Nat} (hi : i < 4) (hj : j < 32) : slot rows i j < 128 := by
  cases rows <;> simp [slot] <;> omega

theorem addr_slot (p : Addr) (rows : Bool) (i j : Nat) :
    ptr p rows i + BitVec.ofNat 64 (offset rows j) = p + BitVec.ofNat 64 (8 * slot rows i j) := by
  rw [ptr, add_ofNat]
  congr 2
  cases rows <;> simp [offset, step, slot] <;> omega

theorem source_slot (m : Mem) (p : Addr) (rows : Bool) (i j : Nat) :
    source m (ptr p rows i) (offset rows j) = wordAt m p (slot rows i j) := by
  rw [source, addr_slot]; rfl

theorem distant (m : Mem) (p : Addr) (i j : Nat) (hi : i < 128) (hj : j < 128)
    (h : i ≠ j) (v : W) :
    wordAt (m.write (p + BitVec.ofNat 64 (8*i)) 8 v) p j = wordAt m p j := by
  apply read_congr
  intro k hk
  apply write_other
  rw [add_ofNat, rind.asm.add_sub_add]
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem written {m p rows n b} (h : Done m p rows n b) (hn : n < 4)
    {f : Nat → W} (hf : ∀ j < 32, f j = cell b (slot rows n j)) :
    Done (writes m (ptr p rows n) rows f 32) p rows (n+1) b := by
  intro i hi j hj
  suffices ∀ k ≤ 32, i < n ∨ j < k →
      wordAt (writes m (ptr p rows n) rows f k) p (slot rows i j) = cell b (slot rows i j) from
    this 32 (by decide) (Or.inr hj)
  intro k hk
  induction k with
  | zero => intro hu; exact h i (by omega) j hj
  | succ k ih =>
    intro hu
    rw [writes, addr_slot]
    by_cases e : i = n ∧ j = k
    · obtain ⟨rfl, rfl⟩ := e
      rw [wordAt, source, rind.asm.read_write8, hf j hj]
    · rw [distant _ _ _ _ (slot_lt _ hn (by omega)) (slot_lt _ (by omega) hj)
        (by cases rows <;> simp [slot] <;> omega)]
      exact ih (by omega) (by omega)

theorem untouched {a b : Addr} (hd : Region.Disjoint ⟨a,1024⟩ ⟨b,1024⟩)
    (m : Mem) (rows : Bool) (n : Nat) (hn : n < 4) (f : Nat → W) (i : Nat) (hi : i < 128) :
    wordAt (writes m (ptr a rows n) rows f 32) b i = wordAt m b i := by
  suffices ∀ k ≤ 32, wordAt (writes m (ptr a rows n) rows f k) b i = wordAt m b i from
    this _ (by decide)
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have hs := slot_lt rows hn (show k < 32 by omega)
    rw [writes, addr_slot, wordAt, source, read_apart hd _ _ _ _
      (by simp only [BitVec.toNat_ofNat]; omega) (by simp only [BitVec.toNat_ofNat]; omega)]
    exact ih (by omega)

theorem cell_xor (x y : Argon2Block) (i : Nat) (hi : i < 128) :
    cell (low.argon2Xor x y) i = cell x i ^^^ cell y i := by
  simp only [cell, low.argon2Xor, Array.make_val]
  rw [getElem!_pos _ _ (by simp; omega), List.getElem_zipWith,
    ← getElem!_pos x.val, ← getElem!_pos y.val]
  rfl

def lineAt (rows : Bool) := if rows then row else column
def number (n : Nat) (right : Bool) := 2*n + right.toNat

theorem slice_spec (rows : Bool) (n : Nat) (f : Nat → W) (b : Argon2Block)
    (h : ∀ j < 32, f (offset rows j) = cell b (slot rows n j)) (right : Bool) :
    slice rows f right = lineAt rows b (number n right) := by
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem (by simp)
  intro i hi hi'
  have hi16 : i < 16 := by simpa using hi
  rw [← getElem!_pos (slice rows f right).val i hi, ← getElem!_pos (lineAt rows b (number n right)).val i hi']
  apply UScalar.eq_of_val_eq
  simp only [UScalar.val, slice_word _ _ _ _ hi16, h (index rows right i) (by cases rows <;> cases right <;> simp [index] <;> omega)]
  cases rows <;> cases right <;>
    simp only [lineAt, Bool.false_eq_true, ↓reduceIte, row_word _ _ _ hi16, column_word _ _ _ hi16,
      slot, index, number, Bool.toNat, Bool.cond_false, Bool.cond_true, cell] <;> apply congrArg (fun k : Nat => b.val[k]!.bv.toNat) <;> omega


def lines (rows : Bool) (b : Argon2Block) (n : Nat) (right : Bool) :=
  lineAt rows b (number n right)

theorem values_lines (rows : Bool) (b : Argon2Block) (n j : Nat) (hj : j < 32) :
    values rows (lines rows b n false) (lines rows b n true) j = cell b (slot rows n j) := by
  have hl : lane rows j < 16 := by cases rows <;> simp [lane] <;> omega
  unfold values
  split <;> rename_i e <;> cases rows <;>
    simp only [lines, lineAt, Bool.false_eq_true, ↓reduceIte, row_word _ _ _ hl, column_word _ _ _ hl,
      slot, number, Bool.toNat, cell] <;>
    simp [which, lane] at * <;> congr 3 <;> omega

def phase (rows : Bool) (b : Argon2Block) :=
  if rows then (List.range 8).foldl rowStep b else (List.range 8).foldl columnStep b

theorem phase_line (rows : Bool) (n : Nat) (hn : n < 4) (b : Argon2Block) (right : Bool) :
    permute (lines rows b n right) = lines rows (phase rows b) n right := by
  have h : number n right < 8 := by cases right <;> simp [number] <;> omega
  cases rows
  · exact (columns_permute b _ h).symm
  · exact (rows_permute b _ h).symm

theorem Has.keep {a b : Addr} (hd : Region.Disjoint ⟨a,1024⟩ ⟨b,1024⟩)
    {m rows n f z} (h : Has m b z) (hn : n < 4) :
    Has (writes m (ptr a rows n) rows f 32) b z := by
  intro i hi
  rw [untouched hd _ _ _ hn _ i hi, h _ hi]

theorem Done.keep {a b : Addr} (hd : Region.Disjoint ⟨a,1024⟩ ⟨b,1024⟩)
    {m rows n f z i} (h : Done m b true i z) (hn : n < 4) (hi : i ≤ 4) :
    Done (writes m (ptr a rows n) rows f 32) b true i z := by
  intro j hj k hk
  rw [untouched hd _ _ _ hn _ _ (slot_lt _ (by omega) hk), h _ hj _ hk]

theorem sub_window {rs : List Region} {a : Addr} (h : InRegions rs a 1024)
    (rows : Bool) (n : Nat) (hn : n < 4) :
    InRegions rs (ptr a rows n) (if rows then 256 else 928) := by
  apply InRegions.sub h
  cases rows <;> simp [step] <;> omega

theorem separate {a b : Addr} (hd : Region.Disjoint ⟨a,1024⟩ ⟨b,1024⟩)
    (rows : Bool) (n : Nat) (hn : n < 4) :
    Region.Disjoint ⟨ptr a rows n, if rows then 256 else 928⟩
                    ⟨ptr b rows n, if rows then 256 else 928⟩ := by
  intro x hx hy
  have sub (p : Addr) (h : (x - ptr p rows n).toNat + 1 ≤ if rows then 256 else 928) :
      (x - p).toNat + 1 ≤ 1024 := by
    have e : step rows n + (if rows then 256 else 928) ≤ 1024 := by cases rows <;> simp [step] <;> omega
    unfold ptr at h
    bv_omega
  exact hd x (sub _ hx) (sub _ hy)
end rind.aarch64.argon2
