module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.X86_64.Poly1305x4Model
public import Rind.X86_64.Ed25519Avx2Vec
public import Rind.VgCurve25519
public import Rind.Poly1305Lanes
@[expose] public section
open Aeneas Aeneas.Std Result rind.simd

/-!
# The AVX2 Poly1305 kernel absorbs its blocks into each lane

`run_spec`: from loose lanes and tight key powers `R8 ≡ R4²`, the model of
`low::x86_64::poly1305::run_avx2` leaves loose lanes that are, modulo `p`, the
lanes `Rind.Poly1305Lanes`'s `absorbAll` gives over every 64 bytes it reads.
No addition or multiplication wraps: `fused_cols` and `carry_loose` bound the
columns.

The registers hold the lanes in the order `[0, 2, 1, 3]`, `order`, which
interleaving two 32-byte loads gives; loading and storing the state permute
by it.
-/

namespace rind.x86_64.poly1305x4

open rind.spec.poly1305 (leNum p value Loose Tight col carry Cols five blockLimbs quadBlock absorb absorbAll)
open rind.spec (bvs length_bvs)
open rind.x86_64.Avx2Vec rind.x86_64.poly1305x4_model
open rind.poly1305x4ops.low.x86_64.poly1305 (mac_5x5 mul_5x5 mac_tail reduce_avx2)

/-- The lane of the message each 64-bit lane of a register holds. -/
def order : Nat → Nat
  | 1 => 2
  | 2 => 1
  | k => k

theorem cases4 {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i < 4, P i := by
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> assumption

theorem cases5 {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) : ∀ i < 5, P i := by
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;> assumption

theorem order_lt : ∀ k < 4, order k < 4 := by decide

theorem order_order : ∀ k < 4, order (order k) = k := by decide

/-- Lane `k`'s limbs. -/
def lane {n : Usize} (x : Std.Array V n) (k : Nat) : Nat → Nat := fun i => L64 x.val[i]! k

theorem L32_of_lt {v : BitVec 256} {k : Nat} (hk : k < 4) (h : L64 v k < 2 ^ 32) : L32 v (2 * k) = L64 v k := by
  have := L64_eq v hk
  omega

theorem arr5 (x : Std.Array V 5#usize) : ∃ a b c d e, x = Std.Array.make 5#usize [a, b, c, d, e] := by
  have hl : x.val.length = 5 := x.property
  match h : x.val, hl with
  | [a, b, c, d, e], _ => exact ⟨a, b, c, d, e, Std.Array.ext _ _ (by rw [h, Std.Array.make_val])⟩

theorem arr4 (x : Std.Array V 4#usize) : ∃ a b c d, x = Std.Array.make 4#usize [a, b, c, d] := by
  have hl : x.val.length = 4 := x.property
  match h : x.val, hl with
  | [a, b, c, d], _ => exact ⟨a, b, c, d, Std.Array.ext _ _ (by rw [h, Std.Array.make_val])⟩

/-! ## Arrays of registers, entry by entry -/

section Index
variable (a b c d e v : V) (k : Nat)
theorem ix0 : Array.index_usize (Std.Array.make 5#usize [a, b, c, d, e]) 0#usize = ok a := by
  simp [Array.index_usize]
theorem ix1 : Array.index_usize (Std.Array.make 5#usize [a, b, c, d, e]) 1#usize = ok b := by
  simp [Array.index_usize]
theorem ix2 : Array.index_usize (Std.Array.make 5#usize [a, b, c, d, e]) 2#usize = ok c := by
  simp [Array.index_usize]
theorem ix3 : Array.index_usize (Std.Array.make 5#usize [a, b, c, d, e]) 3#usize = ok d := by
  simp [Array.index_usize]
theorem ix4 : Array.index_usize (Std.Array.make 5#usize [a, b, c, d, e]) 4#usize = ok e := by
  simp [Array.index_usize]
theorem jx0 : Array.index_usize (Std.Array.make 4#usize [a, b, c, d]) 0#usize = ok a := by
  simp [Array.index_usize]
theorem jx1 : Array.index_usize (Std.Array.make 4#usize [a, b, c, d]) 1#usize = ok b := by
  simp [Array.index_usize]
theorem jx2 : Array.index_usize (Std.Array.make 4#usize [a, b, c, d]) 2#usize = ok c := by
  simp [Array.index_usize]
theorem jx3 : Array.index_usize (Std.Array.make 4#usize [a, b, c, d]) 3#usize = ok d := by
  simp [Array.index_usize]
theorem up0 : Array.update (Std.Array.make 5#usize [a, b, c, d, e]) 0#usize v =
    ok (Std.Array.make 5#usize [v, b, c, d, e]) := by
  simp only [Array.update]; simp; apply Std.Array.ext; simp
theorem up1 : Array.update (Std.Array.make 5#usize [a, b, c, d, e]) 1#usize v =
    ok (Std.Array.make 5#usize [a, v, c, d, e]) := by
  simp only [Array.update]; simp; apply Std.Array.ext; simp
theorem up2 : Array.update (Std.Array.make 5#usize [a, b, c, d, e]) 2#usize v =
    ok (Std.Array.make 5#usize [a, b, v, d, e]) := by
  simp only [Array.update]; simp; apply Std.Array.ext; simp
theorem up3 : Array.update (Std.Array.make 5#usize [a, b, c, d, e]) 3#usize v =
    ok (Std.Array.make 5#usize [a, b, c, v, e]) := by
  simp only [Array.update]; simp; apply Std.Array.ext; simp
theorem up4 : Array.update (Std.Array.make 5#usize [a, b, c, d, e]) 4#usize v =
    ok (Std.Array.make 5#usize [a, b, c, d, v]) := by
  simp only [Array.update]; simp; apply Std.Array.ext; simp
theorem lx0 : lane (Std.Array.make 5#usize [a, b, c, d, e]) k 0 = L64 a k := by simp [lane]
theorem lx1 : lane (Std.Array.make 5#usize [a, b, c, d, e]) k 1 = L64 b k := by simp [lane]
theorem lx2 : lane (Std.Array.make 5#usize [a, b, c, d, e]) k 2 = L64 c k := by simp [lane]
theorem lx3 : lane (Std.Array.make 5#usize [a, b, c, d, e]) k 3 = L64 d k := by simp [lane]
theorem lx4 : lane (Std.Array.make 5#usize [a, b, c, d, e]) k 4 = L64 e k := by simp [lane]
theorem mx0 : lane (Std.Array.make 4#usize [a, b, c, d]) k 0 = L64 a k := by simp [lane]
theorem mx1 : lane (Std.Array.make 4#usize [a, b, c, d]) k 1 = L64 b k := by simp [lane]
theorem mx2 : lane (Std.Array.make 4#usize [a, b, c, d]) k 2 = L64 c k := by simp [lane]
theorem mx3 : lane (Std.Array.make 4#usize [a, b, c, d]) k 3 = L64 d k := by simp [lane]
end Index

/-! ## The translated arithmetic -/

/-- What `key` and `key5` hold, in one lane. -/
def Key (k : Std.Array V 5#usize) (k5 : Std.Array V 4#usize) (j : Nat) (b : Nat → Nat) : Prop :=
  Tight b ∧ (∀ i < 5, lane k j i = b i) ∧ ∀ i < 4, lane k5 j i = 5 * b (i + 1)

theorem col_lt {a b : Nat → Nat} (ha : Loose a) (hb : Tight b) : ∀ i < 5, col a b i < 2 ^ 58 := by
  obtain ⟨c0, c1, c2, c3, c4⟩ := rind.spec.poly1305.col_le (2 ^ 26 + 63) a b
    (fun i hi => by have := ha i hi; omega) hb
  norm_num at c0 c1 c2 c3 c4
  apply cases5 <;> omega

/-- `x · k` added to the columns `d`. -/
theorem mac_5x5_spec (d x k : Std.Array V 5#usize) (k5 : Std.Array V 4#usize) (a b : Nat → Nat → Nat)
    (hd : ∀ j < 4, ∀ i < 5, lane d j i < 2 ^ 60) (ha : ∀ j < 4, Loose (a j))
    (hx : ∀ j < 4, ∀ i < 5, lane x j i = a j i) (hk : ∀ j < 4, Key k k5 j (b j)) :
    mac_5x5 d x k k5 ⦃ r => ∀ j < 4, ∀ i < 5, lane r j i = lane d j i + col (a j) (b j) i ⦄ := by
  obtain ⟨d0, d1, d2, d3, d4, rfl⟩ := arr5 d
  obtain ⟨x0, x1, x2, x3, x4, rfl⟩ := arr5 x
  obtain ⟨k0, k1, k2, k3, k4, rfl⟩ := arr5 k
  obtain ⟨s1, s2, s3, s4, rfl⟩ := arr4 k5
  simp only [mac_5x5, mac_tail, rind.poly1305x4ops.low.x86_64.poly1305.mul_add, ix0, ix1, ix2, ix3, ix4,
    jx0, jx1, jx2, jx3, up0, up1, up2, up3, up4, mul_epu32_eq, add_epi64_eq, bind_ok, WP.spec_ok]
  intro j hj
  obtain ⟨tb, fk, fs⟩ := hk j hj
  have la := ha j hj
  have bd := hd j hj
  have hc := col_lt la tb
  have x0' := hx j hj 0 (by omega); have x1' := hx j hj 1 (by omega); have x2' := hx j hj 2 (by omega)
  have x3' := hx j hj 3 (by omega); have x4' := hx j hj 4 (by omega)
  have k0' := fk 0 (by omega); have k1' := fk 1 (by omega); have k2' := fk 2 (by omega)
  have k3' := fk 3 (by omega); have k4' := fk 4 (by omega)
  have s1' := fs 0 (by omega); have s2' := fs 1 (by omega); have s3' := fs 2 (by omega)
  have s4' := fs 3 (by omega)
  have la0 := la 0 (by omega); have la1 := la 1 (by omega); have la2 := la 2 (by omega)
  have la3 := la 3 (by omega); have la4 := la 4 (by omega)
  have tb0 := tb 0 (by omega); have tb1 := tb 1 (by omega); have tb2 := tb 2 (by omega)
  have tb3 := tb 3 (by omega); have tb4 := tb 4 (by omega)
  simp only [lx0, lx1, lx2, lx3, lx4, mx0, mx1, mx2, mx3, Nat.zero_add, Nat.reduceAdd] at x0' x1' x2' x3' x4' k0' k1' k2' k3' k4' s1' s2' s3' s4'
  rw [← L32_of_lt hj (by omega)] at x0' x1' x2' x3' x4' k0' k1' k2' k3' k4' s1' s2' s3' s4'
  have b0 := bd 0 (by omega); have b1 := bd 1 (by omega); have b2 := bd 2 (by omega)
  have b3 := bd 3 (by omega); have b4 := bd 4 (by omega)
  have c0 := hc 0 (by omega); have c1 := hc 1 (by omega); have c2 := hc 2 (by omega)
  have c3 := hc 3 (by omega); have c4 := hc 4 (by omega)
  simp only [lx0, lx1, lx2, lx3, lx4, col] at b0 b1 b2 b3 b4 c0 c1 c2 c3 c4
  apply cases5 <;>
    simp only [lx0, lx1, lx2, lx3, lx4, L64_add64 _ _ hj, L64_mulu _ _ hj, Nat.mod_add_mod, col,
      x0', x1', x2', x3', x4', k0', k1', k2', k3', k4', s1', s2', s3', s4'] <;>
    rw [Nat.mod_eq_of_lt (by omega)] <;> omega

/-- `x · k`'s columns. -/
theorem mul_5x5_spec (x k : Std.Array V 5#usize) (k5 : Std.Array V 4#usize) (a b : Nat → Nat → Nat)
    (ha : ∀ j < 4, Loose (a j)) (hx : ∀ j < 4, ∀ i < 5, lane x j i = a j i) (hk : ∀ j < 4, Key k k5 j (b j)) :
    mul_5x5 x k k5 ⦃ r => ∀ j < 4, ∀ i < 5, lane r j i = col (a j) (b j) i ⦄ := by
  obtain ⟨x0, x1, x2, x3, x4, rfl⟩ := arr5 x
  obtain ⟨k0, k1, k2, k3, k4, rfl⟩ := arr5 k
  obtain ⟨s1, s2, s3, s4, rfl⟩ := arr4 k5
  simp only [mul_5x5, mac_tail, rind.poly1305x4ops.low.x86_64.poly1305.mul_add, ix0, ix1, ix2, ix3, ix4,
    jx0, jx1, jx2, jx3, up0, up1, up2, up3, up4, mul_epu32_eq, add_epi64_eq, bind_ok, WP.spec_ok]
  intro j hj
  obtain ⟨tb, fk, fs⟩ := hk j hj
  have la := ha j hj
  have hc := col_lt la tb
  have x0' := hx j hj 0 (by omega); have x1' := hx j hj 1 (by omega); have x2' := hx j hj 2 (by omega)
  have x3' := hx j hj 3 (by omega); have x4' := hx j hj 4 (by omega)
  have k0' := fk 0 (by omega); have k1' := fk 1 (by omega); have k2' := fk 2 (by omega)
  have k3' := fk 3 (by omega); have k4' := fk 4 (by omega)
  have s1' := fs 0 (by omega); have s2' := fs 1 (by omega); have s3' := fs 2 (by omega)
  have s4' := fs 3 (by omega)
  have la0 := la 0 (by omega); have la1 := la 1 (by omega); have la2 := la 2 (by omega)
  have la3 := la 3 (by omega); have la4 := la 4 (by omega)
  have tb0 := tb 0 (by omega); have tb1 := tb 1 (by omega); have tb2 := tb 2 (by omega)
  have tb3 := tb 3 (by omega); have tb4 := tb 4 (by omega)
  simp only [lx0, lx1, lx2, lx3, lx4, mx0, mx1, mx2, mx3, Nat.zero_add, Nat.reduceAdd] at x0' x1' x2' x3' x4' k0' k1' k2' k3' k4' s1' s2' s3' s4'
  rw [← L32_of_lt hj (by omega)] at x0' x1' x2' x3' x4' k0' k1' k2' k3' k4' s1' s2' s3' s4'
  have c0 := hc 0 (by omega); have c1 := hc 1 (by omega); have c2 := hc 2 (by omega)
  have c3 := hc 3 (by omega); have c4 := hc 4 (by omega)
  simp only [col] at c0 c1 c2 c3 c4
  apply cases5 <;>
    simp only [lx0, lx1, lx2, lx3, lx4, L64_add64 _ _ hj, L64_mulu _ _ hj, Nat.mod_add_mod, col,
      x0', x1', x2', x3', x4', k0', k1', k2', k3', k4', s1', s2', s3', s4'] <;>
    rw [Nat.mod_eq_of_lt (by omega)]

/-- The mask and bit `run_avx2` broadcasts. -/
abbrev mask : V := set1x64 0x3ffffff#i64
abbrev hibit : V := set1x64 0x1000000#i64

theorem L64_mask (a : V) {k : Nat} (hk : k < 4) : L64 (a &&& mask) k = L64 a k % 2 ^ 26 :=
  L64_and_set1 a _ 26 (by decide) hk

theorem L64_srl (n : Std.I32) (m : Nat) (a : V) {k : Nat} (hk : k < 4) (h : n.bv.toNat % 256 = m)
    (hm : m ≤ 63) : L64 (srli64 n a) k = L64 a k / 2 ^ m := by
  rw [L64_srli64 _ _ hk (by omega), h]

theorem L64_sll (n : Std.I32) (m : Nat) (a : V) {k : Nat} (hk : k < 4) (h : n.bv.toNat % 256 = m)
    (hm : m ≤ 63) : L64 (slli64 n a) k = L64 a k * 2 ^ m % 2 ^ 64 := by
  rw [L64_slli64 _ _ hk (by omega), h]

theorem reduce_spec (d : Std.Array V 5#usize) (hd : ∀ j < 4, Cols (lane d j)) :
    reduce_avx2 d mask ⦃ r => ∀ j < 4, ∀ i < 5, lane r j i = carry (lane d j) i ⦄ := by
  obtain ⟨d0, d1, d2, d3, d4, rfl⟩ := arr5 d
  simp only [reduce_avx2, ix0, ix1, ix2, ix3, ix4, srli_epi64_eq, slli_epi64_eq, and_si256_eq, add_epi64_eq,
    bind_ok, WP.spec_ok]
  intro j hj
  obtain ⟨h0, h1, h2, h3, h4⟩ := hd j hj
  simp only [lx0, lx1, lx2, lx3, lx4] at h0 h1 h2 h3 h4
  have e1 := Nat.mod_eq_of_lt (show L64 d1 j + L64 d0 j / 2 ^ 26 < 2 ^ 64 by omega)
  have e4 := Nat.mod_eq_of_lt (show L64 d4 j + L64 d3 j / 2 ^ 26 < 2 ^ 64 by omega)
  have e2 := Nat.mod_eq_of_lt (show L64 d2 j + (L64 d1 j + L64 d0 j / 2 ^ 26) / 2 ^ 26 < 2 ^ 64 by omega)
  have c4 : ((L64 d4 j + L64 d3 j / 2 ^ 26) / 2 ^ 26 +
      (L64 d4 j + L64 d3 j / 2 ^ 26) / 2 ^ 26 * 2 ^ 2 % 2 ^ 64) % 2 ^ 64 =
        5 * ((L64 d4 j + L64 d3 j / 2 ^ 26) / 2 ^ 26) := by omega
  have f0 := Nat.mod_eq_of_lt
    (show L64 d0 j % 2 ^ 26 + 5 * ((L64 d4 j + L64 d3 j / 2 ^ 26) / 2 ^ 26) < 2 ^ 64 by omega)
  have f3 := Nat.mod_eq_of_lt
    (show L64 d3 j % 2 ^ 26 + (L64 d2 j + (L64 d1 j + L64 d0 j / 2 ^ 26) / 2 ^ 26) / 2 ^ 26 < 2 ^ 64 by omega)
  have g1 := Nat.mod_eq_of_lt (show (L64 d1 j + L64 d0 j / 2 ^ 26) % 2 ^ 26 +
    (L64 d0 j % 2 ^ 26 + 5 * ((L64 d4 j + L64 d3 j / 2 ^ 26) / 2 ^ 26)) / 2 ^ 26 < 2 ^ 64 by omega)
  have g4 := Nat.mod_eq_of_lt (show (L64 d4 j + L64 d3 j / 2 ^ 26) % 2 ^ 26 +
    (L64 d3 j % 2 ^ 26 + (L64 d2 j + (L64 d1 j + L64 d0 j / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26 < 2 ^ 64 by omega)
  apply cases5 <;>
    simp only [lx0, lx1, lx2, lx3, lx4, carry, five, L64_add64 _ _ hj, L64_mask _ hj,
      L64_srl 26#i32 26 _ hj (by decide) (by decide), L64_sll 2#i32 2 _ hj (by decide) (by decide),
      e1, e4, e2, c4, f0, f3, g1, g4]

/-! ## Loads and stores -/

theorem lane64_append0 (y x : BitVec 64) : lane64 (y ++ x) 0 = x := by
  have := x.isLt; have := y.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [lane64, BitVec.extractLsb'_toNat, toNat_append', Nat.shiftRight_eq_div_pow]
  omega

theorem lane64_append1 (y x : BitVec 64) : lane64 (y ++ x) 1 = y := by
  have := x.isLt; have := y.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [lane64, BitVec.extractLsb'_toNat, toNat_append', Nat.shiftRight_eq_div_pow]
  omega

theorem half_ofHalves (f : Nat → BitVec 128) {j : Nat} (hj : j < 2) : half (ofHalves f) j = f j := by
  have := (f 0).isLt; have := (f 1).isLt
  apply BitVec.eq_of_toNat_eq
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
    simp only [half, ofHalves, BitVec.extractLsb'_toNat, toNat_append', Nat.shiftRight_eq_div_pow] <;> omega

theorem lane64x4_ofHalves (f : Nat → BitVec 128) {k : Nat} (hk : k < 4) :
    lane64x4 (ofHalves f) k = lane64 (f (k / 2)) (k % 2) := by
  have := (f 0).isLt; have := (f 1).isLt
  apply BitVec.eq_of_toNat_eq
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
    simp only [lane64x4, lane64, ofHalves, BitVec.extractLsb'_toNat, toNat_append',
      Nat.shiftRight_eq_div_pow] <;> norm_num <;> omega

theorem lane64x4_or (a b : BitVec 256) (i : Nat) :
    lane64x4 (a ||| b) i = lane64x4 a i ||| lane64x4 b i := by
  apply BitVec.eq_of_getLsbD_eq
  intro c hc
  simp [lane64x4, hc]

/-- Eight bytes from `n` as a number. -/
def word (b : List U8) (n : Nat) : Nat := leNum (((bvs b).drop n).take 8)

/-- A 16-byte load's two words. -/
theorem lane64_load (b : List U8) (n : Nat) (hb : n + 16 ≤ b.length) :
    (lane64 (loadBytes ((b.drop n).take 16)) 0).toNat = word b n ∧
      (lane64 (loadBytes ((b.drop n).take 16)) 1).toNat = word b (n + 8) := by
  have e : ((b.drop n).take 16).map (·.bv) = ((bvs b).drop n).take 8 ++ ((bvs b).drop (n + 8)).take 8 := by
    rw [show (16 : Nat) = 8 + 8 from rfl, List.take_add, List.drop_drop, List.map_append]
    simp only [bvs, List.map_take, List.map_drop]
  have hl : (((bvs b).drop n).take 8).length = 8 := by simp [length_bvs]; omega
  have h0 : word b n < 2 ^ 64 := rind.spec.poly1305.leNum_take8_lt _
  have h1 : word b (n + 8) < 2 ^ 64 := rind.spec.poly1305.leNum_take8_lt _
  have t : (loadBytes ((b.drop n).take 16)).toNat = word b n + 2 ^ 64 * word b (n + 8) := by
    rw [loadBytes, rind.vale.leBytesToQuad32, BitVec.toNat_setWidth, rind.spec.toNat_fromLEBytes, e]
    show leNum _ % _ = _
    rw [rind.spec.poly1305.leNum_append, hl, show (256 : Nat) ^ 8 = 2 ^ 64 by norm_num]
    exact Nat.mod_eq_of_lt (by unfold word at h0 h1; omega)
  simp only [lane64, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, t]
  omega

/-- `_mm256_unpacklo_epi64` and `_mm256_unpackhi_epi64`. -/
def unlo (a b : V) : V := ofHalves fun j => lane64 (half b j) 0 ++ lane64 (half a j) 0
def unhi (a b : V) : V := ofHalves fun j => lane64 (half b j) 1 ++ lane64 (half a j) 1

theorem unlo_eq (a b : V) : core.core_arch.x86.avx2._mm256_unpacklo_epi64 a b = ok (unlo a b) := rfl
theorem unhi_eq (a b : V) : core.core_arch.x86.avx2._mm256_unpackhi_epi64 a b = ok (unhi a b) := rfl
theorem or_si256_eq (a b : V) : core.core_arch.x86.avx2._mm256_or_si256 a b = ok (a ||| b) := rfl

/-- The interleaved loads: lane `k` holds block `order k`'s words. -/
theorem L64_interleave (b : List U8) (n : Nat) (hb : n + 64 ≤ b.length) :
    ∀ k < 4, L64 (unlo (load256 b n) (load256 b (n + 32))) k = word b (n + 16 * order k) ∧
      L64 (unhi (load256 b n) (load256 b (n + 32))) k = word b (n + 16 * order k + 8) := by
  have l0 := lane64_load b (n + 16 * 0) (by omega)
  have l1 := lane64_load b (n + 16 * 1) (by omega)
  have l2 := lane64_load b (n + 32 + 16 * 0) (by omega)
  have l3 := lane64_load b (n + 32 + 16 * 1) (by omega)
  have h0 : (0 : Nat) < 2 := by omega
  have h1 : (1 : Nat) < 2 := by omega
  intro k hk
  simp only [L64, unlo, unhi, lane64x4_ofHalves _ hk, load256]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
  · simp only [Nat.zero_div, Nat.zero_mod, lane64_append0, half_ofHalves _ h0]
    exact l0
  · simp only [show 1 / 2 = 0 from rfl, show 1 % 2 = 1 from rfl, lane64_append1, half_ofHalves _ h0]
    exact l2
  · simp only [show 2 / 2 = 1 from rfl, show 2 % 2 = 0 from rfl, lane64_append0, half_ofHalves _ h1]
    exact l1
  · simp only [show 3 / 2 = 1 from rfl, show 3 % 2 = 1 from rfl, lane64_append1, half_ofHalves _ h1]
    exact l3

/-- `load_4blocks_avx2` cuts each lane's block into limbs. -/
theorem load4_spec (b : List U8) (n : Nat) (hb : n + 64 ≤ b.length) :
    load4 b n mask hibit ⦃ m => ∀ k < 4, ∀ i < 5, lane m k i = blockLimbs ((bvs b).drop n) (order k) i ⦄ := by
  simp only [load4, unlo_eq, unhi_eq, srli_epi64_eq, slli_epi64_eq, and_si256_eq, or_si256_eq, bind_ok,
    WP.spec_ok]
  intro k hk
  obtain ⟨hl, hh⟩ := L64_interleave b n hb k hk
  have bl := L64_lt (unlo (load256 b n) (load256 b (n + 32))) k
  have bh := L64_lt (unhi (load256 b n) (load256 b (n + 32))) k
  have el : word b (n + 16 * order k) = leNum ((((bvs b).drop n).drop (16 * order k)).take 8) := by
    rw [List.drop_drop, word]
  have eh : word b (n + 16 * order k + 8) = leNum ((((bvs b).drop n).drop (16 * order k + 8)).take 8) := by
    rw [List.drop_drop, word, Nat.add_assoc]
  have hor (a c : V) : L64 (a ||| c) k = L64 a k ||| L64 c k := by
    simp only [L64, lane64x4_or, BitVec.toNat_or]
  have hbit : L64 hibit k = 2 ^ 24 := by rw [L64_set1x64 _ hk]; decide
  simp only [blockLimbs, ← el, ← eh, ← hl, ← hh]
  apply cases5 <;>
    simp only [lx0, lx1, lx2, lx3, lx4, five, hor, hbit, L64_mask _ hk,
      L64_srl 26#i32 26 _ hk (by decide) (by decide), L64_srl 52#i32 52 _ hk (by decide) (by decide),
      L64_srl 14#i32 14 _ hk (by decide) (by decide), L64_srl 40#i32 40 _ hk (by decide) (by decide),
      L64_sll 12#i32 12 _ hk (by decide) (by decide)]
  · exact rind.spec.poly1305.or_middle _ _ bl
  · exact rind.spec.poly1305.or_hibit _ (by omega)

/-- The limbs of a key power. -/
def limbs (k : Std.Array U32 5#usize) : Nat → Nat := fun i => (k.val[i]!).val

theorem splat_eq (x : U32) : splat x = ok (set1x64 ⟨x.bv.setWidth 64⟩) := rfl

theorem L64_splat (x : U32) {k : Nat} (hk : k < 4) : L64 (set1x64 ⟨x.bv.setWidth 64⟩) k = x.val := by
  have := x.hBounds
  simp only [UScalarTy.numBits] at this
  rw [L64_set1x64 _ hk, BitVec.toNat_setWidth, UScalar.bv_toNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem times5 (x : U32) (h : x.val < 2 ^ 26) : (core.num.U32.wrapping_mul x 5#u32).val = 5 * x.val := by
  have : (core.num.U32.wrapping_mul x 5#u32).val = x.val * 5 % 2 ^ 32 := by
    simp [U32.size_def, U32.numBits_def]
  rw [this]; omega

theorem key_spec (r : Std.Array U32 5#usize) (hr : Tight (limbs r)) :
    ∃ k k5, key r = ok k ∧ key5 r = ok k5 ∧ ∀ j < 4, Key k k5 j (limbs r) := by
  refine ⟨_, _, by simp only [key, splat_eq, bind_ok]; rfl, by simp only [key5, splat_eq, bind_ok]; rfl, ?_⟩
  intro j hj
  refine ⟨hr, ?_, ?_⟩
  · apply cases5 <;> simp only [lx0, lx1, lx2, lx3, lx4, L64_splat _ hj, limbs]
  · have h1 := times5 _ (hr 1 (by omega)); have h2 := times5 _ (hr 2 (by omega))
    have h3 := times5 _ (hr 3 (by omega)); have h4 := times5 _ (hr 4 (by omega))
    apply cases4 <;> simp only [mx0, mx1, mx2, mx3, L64_splat _ hj, limbs, h1, h2, h3, h4, Nat.zero_add, Nat.reduceAdd]

/-- Lane `j` of the state in memory. -/
def stateLane (st : Std.Array (Std.Array U32 4#usize) 5#usize) (j : Nat) : Nat → Nat :=
  fun i => ((st.val[i]!).val[j]!).val

theorem loadLimb_spec (src : Std.Array U32 4#usize) :
    ∃ v, loadLimb src = ok v ∧ ∀ k < 4, L64 v k = (src.val[order k]!).val := by
  refine ⟨_, by simp only [loadLimb, core.core_arch.x86.avx2._mm256_cvtepu32_epi64,
    core.core_arch.x86.avx2._mm256_permute4x64_epi64, bind_ok]; rfl, ?_⟩
  intro k hk
  have sel : (0xd8#i32 : Std.I32).bv.toNat / 4 ^ k % 4 = order k := by
    revert k; decide
  have ho := order_lt k hk
  rw [L64, lane64x4_ofLanes64x4 _ hk, sel, lane64x4_ofLanes64x4 _ ho, lane32_ofLanes32 _ ho,
    BitVec.toNat_setWidth, UScalar.bv_toNat]
  have := (src.val[order k]!).hBounds
  simp only [UScalarTy.numBits] at this
  exact Nat.mod_eq_of_lt (by omega)

theorem storeLimb_spec (v : V) :
    ∃ dst, storeLimb v = ok dst ∧ ∀ k < 4, (dst.val[k]!).val = L32 v (2 * order k) := by
  refine ⟨_, by simp only [storeLimb, shuffle_epi32_eq, core.core_arch.x86.avx._mm256_castsi256_si128,
    core.core_arch.x86.avx2._mm256_extracti128_si256, core.core_arch.x86.sse2._mm_unpacklo_epi32, bind_ok]; rfl, ?_⟩
  have lo (i : Nat) (hi : i < 4) : lane32 ((pshufd 0xd8#i32 v).setWidth 128) i = lane32x8 (pshufd 0xd8#i32 v) i := by
    have := (pshufd 0xd8#i32 v).isLt
    apply BitVec.eq_of_toNat_eq
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      simp only [lane32, lane32x8, BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow] <;>
      omega
  have hi (i : Nat) (h : i < 4) : lane32 (half (pshufd 0xd8#i32 v) 1) i =
      lane32x8 (pshufd 0xd8#i32 v) (4 + i) := by
    rw [lane32_half _ (by omega) h]
  have s (i j : Nat) (h : i < 8) (e : 4 * (i / 4) + (0xd8#i32 : Std.I32).bv.toNat / 4 ^ (i % 4) % 4 = j) :
      (lane32x8 (pshufd 0xd8#i32 v) i).toNat = L32 v j := by
    have := L32_pshufd 0xd8#i32 v h
    rw [e] at this; exact this
  have s0 := s 0 0 (by omega) (by decide); have s1 := s 1 2 (by omega) (by decide)
  have s4 := s 4 4 (by omega) (by decide); have s5 := s 5 6 (by omega) (by decide)
  apply cases4 <;>
    simp [lane32_append4, lo, hi, order, ← UScalar.bv_toNat, s0, s1, s4, s5]

/-! ## Steps -/

/-- Lane by lane, the registers are loose and hold `l` modulo `p`. -/
def Inv (q : Std.Array V 5#usize) (l : Nat → Nat) : Prop :=
  ∀ k < 4, Loose (lane q k) ∧ value (lane q k) ≡ l (order k) [MOD p]

theorem carry_congr {d e : Nat → Nat} (h : ∀ i < 5, d i = e i) : carry d = carry e := by
  simp only [carry, h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega)]

theorem Cols_congr {d e : Nat → Nat} (h : ∀ i < 5, d i = e i) (he : Cols e) : Cols d := by
  simpa only [Cols, h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega)] using he

theorem addLimbs_spec (d m : Std.Array V 5#usize) (hd : ∀ j < 4, ∀ i < 5, lane d j i < 2 ^ 60)
    (hm : ∀ j < 4, ∀ i < 5, lane m j i < 2 ^ 60) :
    addLimbs d m ⦃ r => ∀ j < 4, ∀ i < 5, lane r j i = lane d j i + lane m j i ⦄ := by
  simp only [addLimbs, add_epi64_eq, bind_ok, WP.spec_ok]
  intro j hj
  have h (i : Nat) (hi : i < 5) : (L64 d.val[i]! j + L64 m.val[i]! j) % 2 ^ 64 = lane d j i + lane m j i :=
    Nat.mod_eq_of_lt (by have := hd j hj i hi; have := hm j hj i hi; simp only [lane] at *; omega)
  apply cases5 <;> simp only [lx0, lx1, lx2, lx3, lx4, L64_add64 _ _ hj]
  · exact h 0 (by omega)
  · exact h 1 (by omega)
  · exact h 2 (by omega)
  · exact h 3 (by omega)
  · exact h 4 (by omega)

theorem step8_spec (a : Std.Array V 5#usize) (a5 : Std.Array V 4#usize) (b : Std.Array V 5#usize)
    (b5 : Std.Array V 4#usize) (r8 r4 : Nat → Nat) (ha : ∀ j < 4, Key a a5 j r8) (hb : ∀ j < 4, Key b b5 j r4)
    (hR : value r8 ≡ value r4 * value r4 [MOD p]) (q : Std.Array V 5#usize) (c : Std.Array U8 128#usize)
    (l : Nat → Nat) (hq : Inv q l) :
    step8 a a5 b b5 mask hibit q c ⦃ r => Inv r (absorb (value r4) (absorb (value r4) l ((bvs c.val).take 64))
      ((bvs c.val).drop 64)) ⦄ := by
  have hl : c.val.length = 128 := c.property
  have t8 := (ha 0 (by omega)).1
  have t4 := (hb 0 (by omega)).1
  have b1 (k : Nat) (hk : k < 4) := rind.spec.poly1305.blockLimbs_spec ((bvs c.val).drop 0) (order k)
    (by have := order_lt k hk; simp [length_bvs, hl]; omega)
  have b2 (k : Nat) (hk : k < 4) := rind.spec.poly1305.blockLimbs_spec ((bvs c.val).drop 64) (order k)
    (by have := order_lt k hk; simp [length_bvs, hl]; omega)
  unfold step8
  apply WP.spec_bind (mul_5x5_spec q a a5 (fun j => lane q j) (fun _ => r8) (fun j hj => (hq j hj).1)
    (fun _ _ _ _ => rfl) ha)
  intro d1 hd1
  apply WP.spec_bind (load4_spec c.val 0 (by omega))
  intro m1 hm1
  apply WP.spec_bind (mac_5x5_spec d1 m1 b b5 (fun j => blockLimbs ((bvs c.val).drop 0) (order j)) (fun _ => r4)
    (fun j hj i hi => by
      rw [hd1 j hj i hi]; have := col_lt (hq j hj).1 t8 i hi; omega)
    (fun j hj => (b1 j hj).1.to_loose) hm1 hb)
  intro d2 hd2
  apply WP.spec_bind (load4_spec c.val 64 (by omega))
  intro m2 hm2
  apply WP.spec_bind (addLimbs_spec d2 m2
    (fun j hj i hi => by
      rw [hd2 j hj i hi, hd1 j hj i hi]
      have := col_lt (hq j hj).1 t8 i hi; have := col_lt (b1 j hj).1.to_loose t4 i hi; omega)
    (fun j hj i hi => by rw [hm2 j hj i hi]; have := (b2 j hj).1 i hi; omega))
  intro d3 hd3
  have f (j : Nat) (hj : j < 4) := rind.spec.poly1305.fused_cols (hq j hj).1 t8 (b1 j hj).1 t4 (b2 j hj).1
  have e (j : Nat) (hj : j < 4) (i : Nat) (hi : i < 5) : lane d3 j i = col (lane q j) r8 i +
      col (blockLimbs ((bvs c.val).drop 0) (order j)) r4 i + blockLimbs ((bvs c.val).drop 64) (order j) i := by
    rw [hd3 j hj i hi, hd2 j hj i hi, hd1 j hj i hi, hm2 j hj i hi]
  apply WP.spec_mono (reduce_spec d3 (fun j hj => Cols_congr (e j hj) (f j hj).1))
  intro r hr k hk
  obtain ⟨cl, cv⟩ := rind.spec.poly1305.carry_spec (f k hk).1
  have er (i : Nat) (hi : i < 5) := (hr k hk i hi).trans (congrFun (carry_congr (e k hk)) i)
  refine ⟨fun i hi => by rw [er i hi]; exact cl i hi, ?_⟩
  rw [rind.spec.poly1305.value_congr er]
  refine (cv.trans (f k hk).2).trans ?_
  rw [(b1 k hk).2, (b2 k hk).2, List.drop_zero, ← rind.spec.poly1305.quadBlock_take _ (order_lt k hk)]
  exact ((((hq k hk).2.mul_right _).add_right _).add_right _).trans
    (rind.spec.poly1305.absorb_fused hR l _ _ _)

theorem step4_spec (b : Std.Array V 5#usize) (b5 : Std.Array V 4#usize) (r4 : Nat → Nat)
    (hb : ∀ j < 4, Key b b5 j r4) (q : Std.Array V 5#usize) (c : Std.Array U8 64#usize)
    (l : Nat → Nat) (hq : Inv q l) :
    step4 b b5 mask hibit q c ⦃ r => Inv r (absorb (value r4) l (bvs c.val)) ⦄ := by
  have hl : c.val.length = 64 := c.property
  have t4 := (hb 0 (by omega)).1
  have b1 (k : Nat) (hk : k < 4) := rind.spec.poly1305.blockLimbs_spec ((bvs c.val).drop 0) (order k)
    (by have := order_lt k hk; simp [length_bvs, hl]; omega)
  unfold step4
  apply WP.spec_bind (mul_5x5_spec q b b5 (fun j => lane q j) (fun _ => r4) (fun j hj => (hq j hj).1)
    (fun _ _ _ _ => rfl) hb)
  intro d1 hd1
  apply WP.spec_bind (load4_spec c.val 0 (by omega))
  intro m1 hm1
  apply WP.spec_bind (addLimbs_spec d1 m1
    (fun j hj i hi => by rw [hd1 j hj i hi]; have := col_lt (hq j hj).1 t4 i hi; omega)
    (fun j hj i hi => by rw [hm1 j hj i hi]; have := (b1 j hj).1 i hi; omega))
  intro d2 hd2
  have f (j : Nat) (hj : j < 4) := rind.spec.poly1305.single_cols (hq j hj).1 t4 (b1 j hj).1
  have e (j : Nat) (hj : j < 4) (i : Nat) (hi : i < 5) : lane d2 j i = col (lane q j) r4 i +
      blockLimbs ((bvs c.val).drop 0) (order j) i := by
    rw [hd2 j hj i hi, hd1 j hj i hi, hm1 j hj i hi]
  apply WP.spec_mono (reduce_spec d2 (fun j hj => Cols_congr (e j hj) (f j hj).1))
  intro r hr k hk
  obtain ⟨cl, cv⟩ := rind.spec.poly1305.carry_spec (f k hk).1
  have er (i : Nat) (hi : i < 5) := (hr k hk i hi).trans (congrFun (carry_congr (e k hk)) i)
  refine ⟨fun i hi => by rw [er i hi]; exact cl i hi, ?_⟩
  rw [rind.spec.poly1305.value_congr er]
  refine (cv.trans (f k hk).2).trans ?_
  rw [(b1 k hk).2, List.drop_zero]
  exact ((hq k hk).2.mul_right _).add_right _

/-- Every 64 bytes the kernel reads, in order. -/
def quads (cs : List (Std.Array U8 128#usize)) (c : Option (Std.Array U8 64#usize)) : List (List (BitVec 8)) :=
  cs.flatMap (fun c => [(bvs c.val).take 64, (bvs c.val).drop 64]) ++ c.toList.map fun c => bvs c.val

theorem steps_spec (a : Std.Array V 5#usize) (a5 : Std.Array V 4#usize) (b : Std.Array V 5#usize)
    (b5 : Std.Array V 4#usize) (r8 r4 : Nat → Nat) (ha : ∀ j < 4, Key a a5 j r8) (hb : ∀ j < 4, Key b b5 j r4)
    (hR : value r8 ≡ value r4 * value r4 [MOD p]) (cs : List (Std.Array U8 128#usize)) :
    ∀ (q : Std.Array V 5#usize) (l : Nat → Nat), Inv q l →
      cs.foldlM (step8 a a5 b b5 mask hibit) q ⦃ r => Inv r (absorbAll (value r4) l
        (cs.flatMap fun c => [(bvs c.val).take 64, (bvs c.val).drop 64])) ⦄ := by
  induction cs with
  | nil => intro q l hq; exact (WP.spec_ok _).2 hq
  | cons c cs ih =>
    intro q l hq
    rw [List.foldlM_cons]
    apply WP.spec_bind (step8_spec a a5 b b5 r8 r4 ha hb hR q c l hq)
    intro r hr
    have e : absorbAll (value r4) l ((c :: cs).flatMap fun c => [(bvs c.val).take 64, (bvs c.val).drop 64]) =
        absorbAll (value r4) (absorb (value r4) (absorb (value r4) l ((bvs c.val).take 64)) ((bvs c.val).drop 64))
          (cs.flatMap fun c => [(bvs c.val).take 64, (bvs c.val).drop 64]) := by
      simp only [absorbAll, List.flatMap_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [e]
    exact ih r _ hr

/-- The kernel's contract: each lane absorbs its blocks with `r^4`. -/
theorem run_spec (st : Std.Array (Std.Array U32 4#usize) 5#usize) (r4 r8 : Std.Array U32 5#usize)
    (cs : Slice (Std.Array U8 128#usize)) (c : Option (Std.Array U8 64#usize))
    (hs : ∀ j < 4, Loose (stateLane st j)) (h4 : Tight (limbs r4)) (h8 : Tight (limbs r8))
    (hR : value (limbs r8) ≡ value (limbs r4) * value (limbs r4) [MOD p]) :
    run st r4 r8 cs c ⦃ out => ∀ j < 4, Loose (stateLane out j) ∧
      value (stateLane out j) ≡
        absorbAll (value (limbs r4)) (fun j => value (stateLane st j)) (quads cs.val c) j [MOD p] ⦄ := by
  obtain ⟨a, a5, ea, ea5, ha⟩ := key_spec r8 h8
  obtain ⟨b, b5, eb, eb5, hb⟩ := key_spec r4 h4
  obtain ⟨p0, e0, v0⟩ := loadLimb_spec st.val[0]!
  obtain ⟨p1, e1, v1⟩ := loadLimb_spec st.val[1]!
  obtain ⟨p2, e2, v2⟩ := loadLimb_spec st.val[2]!
  obtain ⟨p3, e3, v3⟩ := loadLimb_spec st.val[3]!
  obtain ⟨p4, e4, v4⟩ := loadLimb_spec st.val[4]!
  unfold run
  simp only [e0, e1, e2, e3, e4, ea, ea5, eb, eb5, set1_epi64x_eq, bind_ok]
  have h0 : Inv (Std.Array.make 5#usize [p0, p1, p2, p3, p4]) (fun j => value (stateLane st j)) := by
    intro k hk
    have e : ∀ i < 5, lane (Std.Array.make 5#usize [p0, p1, p2, p3, p4]) k i = stateLane st (order k) i := by
      apply cases5 <;> simp only [lx0, lx1, lx2, lx3, lx4, stateLane]
      · exact v0 k hk
      · exact v1 k hk
      · exact v2 k hk
      · exact v3 k hk
      · exact v4 k hk
    exact ⟨fun i hi => by rw [e i hi]; exact hs _ (order_lt k hk) i hi,
      by rw [rind.spec.poly1305.value_congr e]⟩
  apply WP.spec_bind (steps_spec a a5 b b5 _ _ ha hb hR cs.val _ _ h0)
  intro q hq
  have hlast : (match c with
      | none => ok q
      | some chunk4 => step4 b b5 mask hibit q chunk4) ⦃ r => Inv r (absorbAll (value (limbs r4))
        (fun j => value (stateLane st j)) (quads cs.val c)) ⦄ := by
    cases c with
    | none => simpa [quads] using hq
    | some c =>
      apply WP.spec_mono (step4_spec b b5 _ hb q c _ hq)
      intro r hr
      simpa [quads, absorbAll, List.foldl_append] using hr
  apply WP.spec_bind hlast
  intro r hr
  obtain ⟨s0, f0, w0⟩ := storeLimb_spec r.val[0]!
  obtain ⟨s1, f1, w1⟩ := storeLimb_spec r.val[1]!
  obtain ⟨s2, f2, w2⟩ := storeLimb_spec r.val[2]!
  obtain ⟨s3, f3, w3⟩ := storeLimb_spec r.val[3]!
  obtain ⟨s4, f4, w4⟩ := storeLimb_spec r.val[4]!
  simp only [f0, f1, f2, f3, f4, bind_ok, WP.spec_ok]
  intro j hj
  have ho := order_lt j hj
  obtain ⟨hl, hv⟩ := hr (order j) ho
  have e : ∀ i < 5, stateLane (Std.Array.make 5#usize [s0, s1, s2, s3, s4]) j i = lane r (order j) i := by
    have g (i : Nat) (hi : i < 5) : L32 r.val[i]! (2 * order j) = lane r (order j) i :=
      L32_of_lt ho (by have := hl i hi; simp only [lane] at this; omega)
    apply cases5 <;> simp only [stateLane, Std.Array.make_val, List.getElem!_cons_zero, List.getElem!_cons_succ]
    · exact (w0 j hj).trans (g 0 (by omega))
    · exact (w1 j hj).trans (g 1 (by omega))
    · exact (w2 j hj).trans (g 2 (by omega))
    · exact (w3 j hj).trans (g 3 (by omega))
    · exact (w4 j hj).trans (g 4 (by omega))
  refine ⟨fun i hi => by rw [e i hi]; exact hl i hi, ?_⟩
  rw [rind.spec.poly1305.value_congr e]
  rwa [order_order j hj] at hv

end rind.x86_64.poly1305x4
