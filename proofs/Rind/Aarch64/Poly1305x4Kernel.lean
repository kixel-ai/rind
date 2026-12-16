module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Aarch64.Poly1305x4Model
public import Rind.RowSelect
public import Rind.VgCurve25519
public import Rind.Poly1305Lanes
@[expose] public section
open Aeneas Aeneas.Std Result rind.simd

/-!
# The NEON Poly1305 kernel absorbs its blocks into each lane

`run_spec`: from loose lanes and tight key powers `R8 ≡ R4²`, the model of
`low::aarch64::poly1305::run_neon` leaves loose lanes that are, modulo `p`, the
lanes `Rind.Poly1305Lanes`'s `absorbAll` gives over every 64 bytes it reads.
No addition or multiplication wraps: `fused_cols` and `carry_loose` bound the
columns.

A register holds one limb of all four lanes, in the order of their blocks. A
column's four doublewords take two registers, `W`.
-/

namespace rind.aarch64.poly1305x4

open rind.spec.poly1305 (leNum p value Loose Tight col carry Cols five blockLimbs quadBlock absorb absorbAll
  cases4 cases5 col_lt carry_congr Cols_congr)
open rind.spec (bvs length_bvs)
open rind.aarch64.poly1305x4_model
open rind.poly1305x4neonops.low.aarch64.poly1305 (KeyVec mac_5x5 mul_5x5 mac_tail mul_lane mla_lane addw reduce_neon)

/-! ## Lanes as numbers -/

/-- Word lane `k`. -/
def L32 (v : V) (k : Nat) : Nat := (lane32 v k).toNat

/-- Doubleword lane `k`. -/
def L64 (v : V) (k : Nat) : Nat := (lane64 v k).toNat

/-- Doubleword `k` of a column's four. -/
def D (w : W) (k : Nat) : Nat := if k < 2 then L64 w.1 k else L64 w.2 (k - 2)

theorem L32_lt (v : V) (k : Nat) : L32 v k < 2 ^ 32 := (lane32 v k).isLt

theorem L64_lt (v : V) (k : Nat) : L64 v k < 2 ^ 64 := (lane64 v k).isLt

theorem toNat_append' {m n : Nat} (x : BitVec m) (y : BitVec n) :
    (x ++ y).toNat = x.toNat * 2 ^ n + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]

theorem L32_of (f : Nat → BitVec 32) {k : Nat} (hk : k < 4) : L32 (ofLanes32 f) k = (f k).toNat := by
  rw [L32, rind.select.lane32_ofLanes32 f hk]

theorem L64_append0 (y x : BitVec 64) : L64 (y ++ x) 0 = x.toNat := by
  have := x.isLt; have := y.isLt
  simp only [L64, lane64, BitVec.extractLsb'_toNat, toNat_append', Nat.shiftRight_eq_div_pow]
  omega

theorem L64_append1 (y x : BitVec 64) : L64 (y ++ x) 1 = y.toNat := by
  have := x.isLt; have := y.isLt
  simp only [L64, lane64, BitVec.extractLsb'_toNat, toNat_append', Nat.shiftRight_eq_div_pow]
  omega

/-- A vector given by its two doublewords. -/
theorem L64_pair (f : Nat → BitVec 64) {i : Nat} (hi : i < 2) : L64 (f 1 ++ f 0) i = (f i).toNat := by
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · exact L64_append0 _ _
  · exact L64_append1 _ _

/-- The words of a doubleword lane, as `vget_low_u32` and the `high`
instructions take them. -/
theorem half_word (x : V) {h i : Nat} (hh : h < 2) (hi : i < 2) :
    ((lane64 x h).extractLsb' (32 * i) 32).toNat = L32 x (2 * h + i) := by
  have := x.isLt
  rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl <;> rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    simp only [L32, lane64, lane32, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] <;> omega

/-- Limb `i` of lane `k`. -/
def lane (x : Std.Array V 5#usize) (k : Nat) : Nat → Nat := fun i => L32 x.val[i]! k

/-- Column `i` of lane `k`. -/
def wide (d : Std.Array W 5#usize) (k : Nat) : Nat → Nat := fun i => D d.val[i]! k

/-! ## Arrays, entry by entry -/

section Index
variable {α : Type} (a b c d e v : α)

theorem arr5 (x : Std.Array α 5#usize) : ∃ a b c d e, x = Std.Array.make 5#usize [a, b, c, d, e] := by
  have hl : x.val.length = 5 := x.property
  match h : x.val, hl with
  | [a, b, c, d, e], _ => exact ⟨a, b, c, d, e, Std.Array.ext _ _ (by rw [h, Std.Array.make_val])⟩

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
end Index

section Lanes
variable (a b c d e : V) (k : Nat)
theorem lx0 : lane (Std.Array.make 5#usize [a, b, c, d, e]) k 0 = L32 a k := by simp [lane]
theorem lx1 : lane (Std.Array.make 5#usize [a, b, c, d, e]) k 1 = L32 b k := by simp [lane]
theorem lx2 : lane (Std.Array.make 5#usize [a, b, c, d, e]) k 2 = L32 c k := by simp [lane]
theorem lx3 : lane (Std.Array.make 5#usize [a, b, c, d, e]) k 3 = L32 d k := by simp [lane]
theorem lx4 : lane (Std.Array.make 5#usize [a, b, c, d, e]) k 4 = L32 e k := by simp [lane]
end Lanes

section Columns
variable (a b c d e : W) (k : Nat)
theorem wx0 : wide (Std.Array.make 5#usize [a, b, c, d, e]) k 0 = D a k := by simp [wide]
theorem wx1 : wide (Std.Array.make 5#usize [a, b, c, d, e]) k 1 = D b k := by simp [wide]
theorem wx2 : wide (Std.Array.make 5#usize [a, b, c, d, e]) k 2 = D c k := by simp [wide]
theorem wx3 : wide (Std.Array.make 5#usize [a, b, c, d, e]) k 3 = D d k := by simp [wide]
theorem wx4 : wide (Std.Array.make 5#usize [a, b, c, d, e]) k 4 = D e k := by simp [wide]
end Columns

/-! ## Products by one word of the key -/

/-- `vmull_laneq_u32` of the words of doubleword `h` of `x`. -/
def mull (L : Std.I32) (x k : V) (h : Nat) : V :=
  let word (i : Nat) := ((lane64 x h).extractLsb' (32 * i) 32).setWidth 64 *
    (lane32 k (L.bv.toNat % 4)).setWidth 64
  word 1 ++ word 0

/-- `vaddq_u64`. -/
def add (a b : V) : V := (lane64 a 1 + lane64 b 1) ++ (lane64 a 0 + lane64 b 0)

/-- `vaddw_u32` of the words of doubleword `h` of `x`. -/
def addWords (a x : V) (h : Nat) : V :=
  let word (i : Nat) := lane64 a i + ((lane64 x h).extractLsb' (32 * i) 32).setWidth 64
  word 1 ++ word 0

/-- `mul_lane` and `mla_lane`. -/
def mul (L : Std.I32) (x k : V) : W := (mull L x k 0, mull L x k 1)
def mla (L : Std.I32) (d : W) (x k : V) : W := (add d.1 (mull L x k 0), add d.2 (mull L x k 1))

section Intrinsics
open core.core_arch.arm_shared.neon.generated core.core_arch.aarch64.neon.generated
variable (L : Std.I32) (a b x k : V)
theorem low_eq : vget_low_u32 x = ok (lane64 x 0) := rfl
theorem mull_low_eq : vmull_laneq_u32 L (lane64 x 0) k = ok (mull L x k 0) := rfl
theorem mull_high_eq : vmull_high_laneq_u32 L x k = ok (mull L x k 1) := rfl
theorem mlal_low_eq : vmlal_laneq_u32 L a (lane64 x 0) k = ok (add a (mull L x k 0)) := by
  simp only [vmlal_laneq_u32, mull_low_eq, bind_ok]; rfl
theorem mlal_high_eq : vmlal_high_laneq_u32 L a x k = ok (add a (mull L x k 1)) := by
  simp only [vmlal_high_laneq_u32, vmlal_laneq_u32,
    show vmull_laneq_u32 L (lane64 x 1) k = ok (mull L x k 1) from rfl, bind_ok]
  rfl
theorem addw_low_eq : vaddw_u32 a (lane64 x 0) = ok (addWords a x 0) := rfl
theorem addw_high_eq : vaddw_high_u32 a x = ok (addWords a x 1) := rfl
theorem add_eq : vaddq_u64 a b = ok (add a b) := rfl
theorem and64_eq : vandq_u64 a b = ok (a &&& b) := rfl
theorem and32_eq : vandq_u32 a b = ok (a &&& b) := rfl
theorem or32_eq : vorrq_u32 a b = ok (a ||| b) := rfl
theorem cast_eq : vreinterpretq_u32_u64 a = ok a := rfl
end Intrinsics

theorem mul_lane_eq (L : Std.I32) (x k : V) : mul_lane L x k = ok (mul L x k) := by
  simp only [mul_lane, low_eq, mull_low_eq, mull_high_eq, bind_ok, mul]
theorem mla_lane_eq (L : Std.I32) (d : W) (x k : V) : mla_lane L d x k = ok (mla L d x k) := by
  obtain ⟨d0, d1⟩ := d
  simp only [mla_lane, low_eq, mlal_low_eq, mlal_high_eq, bind_ok, mla, uncurry_apply_pair]
theorem addw_eq (d : W) (x : V) : addw d x = ok (addWords d.1 x 0, addWords d.2 x 1) := by
  obtain ⟨d0, d1⟩ := d
  simp only [addw, low_eq, addw_low_eq, addw_high_eq, bind_ok, uncurry_apply_pair]

theorem L64_add (a b : V) {i : Nat} (hi : i < 2) : L64 (add a b) i = (L64 a i + L64 b i) % 2 ^ 64 := by
  rw [add, L64_pair (fun i => lane64 a i + lane64 b i) hi, BitVec.toNat_add]; rfl

theorem L64_mull (L : Std.I32) (x k : V) {h i : Nat} (hh : h < 2) (hi : i < 2) :
    L64 (mull L x k h) i = L32 x (2 * h + i) * L32 k (L.bv.toNat % 4) := by
  have a := L32_lt x (2 * h + i)
  have b := L32_lt k (L.bv.toNat % 4)
  have m : L32 x (2 * h + i) * L32 k (L.bv.toNat % 4) < 2 ^ 64 :=
    lt_of_lt_of_le (Nat.mul_lt_mul'' a b) (by norm_num)
  rw [mull, L64_pair (fun i => ((lane64 x h).extractLsb' (32 * i) 32).setWidth 64 *
    (lane32 k (L.bv.toNat % 4)).setWidth 64) hi, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    half_word x hh hi, show (lane32 k (L.bv.toNat % 4)).toNat = L32 k (L.bv.toNat % 4) from rfl,
    Nat.mod_eq_of_lt (lt_trans a (by norm_num)), Nat.mod_eq_of_lt (lt_trans b (by norm_num)), Nat.mod_eq_of_lt m]

theorem L64_addWords (a x : V) {h i : Nat} (hh : h < 2) (hi : i < 2) :
    L64 (addWords a x h) i = (L64 a i + L32 x (2 * h + i)) % 2 ^ 64 := by
  rw [addWords, L64_pair (fun i => lane64 a i + ((lane64 x h).extractLsb' (32 * i) 32).setWidth 64) hi,
    BitVec.toNat_add, BitVec.toNat_setWidth, half_word x hh hi,
    Nat.mod_eq_of_lt (lt_trans (L32_lt _ _) (by norm_num))]
  rfl

/-- A column's lane in its register. -/
theorem D_lo (w : W) {k : Nat} (h : k < 2) : D w k = L64 w.1 k := by simp [D, h]
theorem D_hi (w : W) {i : Nat} : D w (2 + i) = L64 w.2 i := by
  rw [D, ite_eq_right (by omega), Nat.add_sub_cancel_left]

theorem D_mul (L : Std.I32) (x k : V) {j : Nat} (hj : j < 4) :
    D (mul L x k) j = L32 x j * L32 k (L.bv.toNat % 4) := by
  by_cases h : j < 2
  · rw [D_lo _ h, mul, L64_mull L x k (by omega) h, Nat.mul_zero, Nat.zero_add]
  · obtain ⟨i, rfl⟩ : ∃ i, j = 2 + i := ⟨j - 2, by omega⟩
    rw [D_hi, mul, L64_mull L x k (by omega) (by omega)]

theorem D_mla (L : Std.I32) (d : W) (x k : V) {j : Nat} (hj : j < 4) :
    D (mla L d x k) j = (D d j + L32 x j * L32 k (L.bv.toNat % 4)) % 2 ^ 64 := by
  by_cases h : j < 2
  · rw [D_lo _ h, D_lo _ h, mla, L64_add _ _ h, L64_mull L x k (by omega) h, Nat.mul_zero, Nat.zero_add]
  · obtain ⟨i, rfl⟩ : ∃ i, j = 2 + i := ⟨j - 2, by omega⟩
    rw [D_hi, D_hi, mla, L64_add _ _ (by omega), L64_mull L x k (by omega) (by omega)]

theorem D_addw (d : W) (x : V) {j : Nat} (hj : j < 4) :
    D (addWords d.1 x 0, addWords d.2 x 1) j = (D d j + L32 x j) % 2 ^ 64 := by
  by_cases h : j < 2
  · rw [D_lo _ h, D_lo _ h, L64_addWords _ _ (by omega) h, Nat.mul_zero, Nat.zero_add]
  · obtain ⟨i, rfl⟩ : ∃ i, j = 2 + i := ⟨j - 2, by omega⟩
    rw [D_hi, D_hi, L64_addWords _ _ (by omega) (by omega)]

theorem im0 : (0#i32 : Std.I32).bv.toNat % 4 = 0 := by decide
theorem im1 : (1#i32 : Std.I32).bv.toNat % 4 = 1 := by decide
theorem im2 : (2#i32 : Std.I32).bv.toNat % 4 = 2 := by decide
theorem im3 : (3#i32 : Std.I32).bv.toNat % 4 = 3 := by decide

/-! ## The translated arithmetic -/

/-- What `KeyVec::pack` holds of the limbs `b`. -/
structure Key (k : KeyVec) (b : Nat → Nat) : Prop where
  tight : Tight b
  k0 : L32 k.k0123 0 = b 0
  k1 : L32 k.k0123 1 = b 1
  k2 : L32 k.k0123 2 = b 2
  k3 : L32 k.k0123 3 = b 3
  k4 : L32 k.k4s 0 = b 4
  s1 : L32 k.k4s 1 = 5 * b 1
  s2 : L32 k.k4s 2 = 5 * b 2
  s3 : L32 k.k4s 3 = 5 * b 3
  s4 : L32 k.k54 0 = 5 * b 4

/-- `x · k` added to the columns `d`. -/
theorem mac_5x5_spec (d : Std.Array W 5#usize) (x : Std.Array V 5#usize) (k : KeyVec) (b : Nat → Nat)
    (hd : ∀ j < 4, ∀ i < 5, wide d j i < 2 ^ 60) (hx : ∀ j < 4, Loose (lane x j)) (hk : Key k b) :
    mac_5x5 d x k ⦃ r => ∀ j < 4, ∀ i < 5, wide r j i = wide d j i + col (lane x j) b i ⦄ := by
  obtain ⟨d0, d1, d2, d3, d4, rfl⟩ := arr5 d
  obtain ⟨x0, x1, x2, x3, x4, rfl⟩ := arr5 x
  simp only [mac_5x5, mac_tail, ix0, ix1, ix2, ix3, ix4, up0, up1, up2, up3, up4, mla_lane_eq, bind_ok, WP.spec_ok]
  intro j hj
  have bd := hd j hj
  have hc := col_lt (hx j hj) hk.tight
  have b0 := bd 0 (by omega); have b1 := bd 1 (by omega); have b2 := bd 2 (by omega)
  have b3 := bd 3 (by omega); have b4 := bd 4 (by omega)
  have c0 := hc 0 (by omega); have c1 := hc 1 (by omega); have c2 := hc 2 (by omega)
  have c3 := hc 3 (by omega); have c4 := hc 4 (by omega)
  simp only [wx0, wx1, wx2, wx3, wx4, lx0, lx1, lx2, lx3, lx4, col] at b0 b1 b2 b3 b4 c0 c1 c2 c3 c4
  apply cases5 <;>
    simp only [wx0, wx1, wx2, wx3, wx4, lx0, lx1, lx2, lx3, lx4, D_mla _ _ _ _ hj, im0, im1, im2, im3,
      Nat.mod_add_mod, col, hk.k0, hk.k1, hk.k2, hk.k3, hk.k4, hk.s1, hk.s2, hk.s3, hk.s4] <;>
    rw [Nat.mod_eq_of_lt (by omega)] <;> omega

/-- `x · k`'s columns. -/
theorem mul_5x5_spec (x : Std.Array V 5#usize) (k : KeyVec) (b : Nat → Nat)
    (hx : ∀ j < 4, Loose (lane x j)) (hk : Key k b) :
    mul_5x5 x k ⦃ r => ∀ j < 4, ∀ i < 5, wide r j i = col (lane x j) b i ⦄ := by
  obtain ⟨x0, x1, x2, x3, x4, rfl⟩ := arr5 x
  simp only [mul_5x5, mac_tail, ix0, ix1, ix2, ix3, ix4, up0, up1, up2, up3, up4, mul_lane_eq, mla_lane_eq,
    bind_ok, WP.spec_ok]
  intro j hj
  have hc := col_lt (hx j hj) hk.tight
  have c0 := hc 0 (by omega); have c1 := hc 1 (by omega); have c2 := hc 2 (by omega)
  have c3 := hc 3 (by omega); have c4 := hc 4 (by omega)
  simp only [lx0, lx1, lx2, lx3, lx4, col] at c0 c1 c2 c3 c4
  apply cases5 <;>
    simp only [wx0, wx1, wx2, wx3, wx4, lx0, lx1, lx2, lx3, lx4, D_mla _ _ _ _ hj, D_mul _ _ _ hj, im0, im1,
      im2, im3, Nat.mod_add_mod, col, hk.k0, hk.k1, hk.k2, hk.k3, hk.k4, hk.s1, hk.s2, hk.s3, hk.s4] <;>
    rw [Nat.mod_eq_of_lt (by omega)]

/-! ## The carries -/

/-- `vshrq_n_u64`, `vshlq_n_u64` and `vuzp1q_u32`. -/
def srl (n : Std.I32) (a : V) : V := (lane64 a 1 >>> n.bv.toNat) ++ (lane64 a 0 >>> n.bv.toNat)
def sll (n : Std.I32) (a : V) : V := (lane64 a 1 <<< (n.bv.toNat % 64)) ++ (lane64 a 0 <<< (n.bv.toNat % 64))
def uzp (a b : V) : V := (lane32 b 2 ++ lane32 b 0) ++ (lane32 a 2 ++ lane32 a 0)

theorem srl_eq (n : Std.I32) (a : V) :
    core.core_arch.arm_shared.neon.generated.vshrq_n_u64 n a = ok (srl n a) := rfl
theorem sll_eq (n : Std.I32) (a : V) :
    core.core_arch.arm_shared.neon.generated.vshlq_n_u64 n a = ok (sll n a) := rfl
theorem uzp_eq (a b : V) : core.core_arch.aarch64.neon.generated.vuzp1q_u32 a b = ok (uzp a b) := rfl

/-- The masks and bit `run_neon` broadcasts. -/
abbrev mask : V := ofLanes32 fun _ => (0x3ffffff#u32 : U32).bv
abbrev hibit : V := ofLanes32 fun _ => (0x1000000#u32 : U32).bv
abbrev mask64 : V := (0x3ffffff#u64 : U64).bv ++ (0x3ffffff#u64 : U64).bv

theorem L64_srl26 (a : V) {i : Nat} (hi : i < 2) : L64 (srl 26#i32 a) i = L64 a i / 2 ^ 26 := by
  rw [srl, L64_pair (fun i => lane64 a i >>> (26#i32 : Std.I32).bv.toNat) hi, BitVec.toNat_ushiftRight,
    show (26#i32 : Std.I32).bv.toNat = 26 by decide, Nat.shiftRight_eq_div_pow]
  rfl

theorem L64_sll2 (a : V) {i : Nat} (hi : i < 2) : L64 (sll 2#i32 a) i = L64 a i * 2 ^ 2 % 2 ^ 64 := by
  rw [sll, L64_pair (fun i => lane64 a i <<< ((2#i32 : Std.I32).bv.toNat % 64)) hi, BitVec.toNat_shiftLeft,
    show (2#i32 : Std.I32).bv.toNat % 64 = 2 by decide, Nat.shiftLeft_eq]
  rfl

theorem L64_mask (a : V) {i : Nat} (hi : i < 2) : L64 (a &&& mask64) i = L64 a i % 2 ^ 26 := by
  have e : lane64 (a &&& mask64) i = lane64 a i &&& lane64 mask64 i := by
    apply BitVec.eq_of_getLsbD_eq
    intro c hc
    simp [lane64, hc]
  have m : (lane64 mask64 i).toNat = 2 ^ 26 - 1 := by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> decide
  rw [L64, e, BitVec.toNat_and, m, Nat.and_two_pow_sub_one_eq_mod]
  rfl

/-- The even words of two registers are their doublewords' low halves. -/
theorem L32_uzp (a b : V) {j : Nat} (hj : j < 4) : L32 (uzp a b) j = D (a, b) j % 2 ^ 32 := by
  have := a.isLt; have := b.isLt
  have e0 := (lane32 a 0).isLt; have e1 := (lane32 a 2).isLt
  have e2 := (lane32 b 0).isLt; have e3 := (lane32 b 2).isLt
  have w (x : V) {i : Nat} (hi : i < 2) : (lane32 x (2 * i)).toNat = L64 x i % 2 ^ 32 := by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      simp only [L64, lane64, lane32, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] <;> omega
  have t : (uzp a b).toNat = ((lane32 b 2).toNat * 2 ^ 32 + (lane32 b 0).toNat) * 2 ^ 64 +
      ((lane32 a 2).toNat * 2 ^ 32 + (lane32 a 0).toNat) :=
    (toNat_append' (m := 64) (n := 64) _ _).trans (congrArg₂ (fun x y => x * 2 ^ 64 + y)
      (toNat_append' (m := 32) (n := 32) _ _) (toNat_append' (m := 32) (n := 32) _ _))
  have u : L32 (uzp a b) j = ([lane32 a 0, lane32 a 2, lane32 b 0, lane32 b 2][j]!).toNat := by
    rw [L32, lane32, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, t]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
      simp only [List.getElem!_cons_zero, List.getElem!_cons_succ] <;> omega
  rw [u]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
  · exact w a (i := 0) (by omega)
  · exact w a (i := 1) (by omega)
  · exact w b (i := 0) (by omega)
  · exact w b (i := 1) (by omega)

/-- `reduce_neon`'s carries in one register of each column. -/
def red (d0 d1 d2 d3 d4 : V) : V × V × V × V × V :=
  let e1 := add d1 (srl 26#i32 d0)
  let e4 := add d4 (srl 26#i32 d3)
  let e2 := add d2 (srl 26#i32 e1)
  let c4 := srl 26#i32 e4
  let f0 := add (d0 &&& mask64) (add c4 (sll 2#i32 c4))
  let f3 := add (d3 &&& mask64) (srl 26#i32 e2)
  (f0 &&& mask64, add (e1 &&& mask64) (srl 26#i32 f0), e2 &&& mask64, f3 &&& mask64,
    add (e4 &&& mask64) (srl 26#i32 f3))

theorem red_spec (d0 d1 d2 d3 d4 : V) {i : Nat} (hi : i < 2)
    (h : Cols (five (L64 d0 i) (L64 d1 i) (L64 d2 i) (L64 d3 i) (L64 d4 i))) :
    let c := carry (five (L64 d0 i) (L64 d1 i) (L64 d2 i) (L64 d3 i) (L64 d4 i))
    let r := red d0 d1 d2 d3 d4
    L64 r.1 i = c 0 ∧ L64 r.2.1 i = c 1 ∧ L64 r.2.2.1 i = c 2 ∧ L64 r.2.2.2.1 i = c 3 ∧ L64 r.2.2.2.2 i = c 4 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  simp only [five] at h0 h1 h2 h3 h4
  simp only [red, carry, five, L64_add _ _ hi, L64_srl26 _ hi, L64_sll2 _ hi, L64_mask _ hi]
  generalize L64 d0 i = a0 at *
  generalize L64 d1 i = a1 at *
  generalize L64 d2 i = a2 at *
  generalize L64 d3 i = a3 at *
  generalize L64 d4 i = a4 at *
  have e1 := Nat.mod_eq_of_lt (show a1 + a0 / 2 ^ 26 < 2 ^ 64 by omega)
  have e4 := Nat.mod_eq_of_lt (show a4 + a3 / 2 ^ 26 < 2 ^ 64 by omega)
  have e2 := Nat.mod_eq_of_lt (show a2 + (a1 + a0 / 2 ^ 26) / 2 ^ 26 < 2 ^ 64 by omega)
  have c4 : ((a4 + a3 / 2 ^ 26) / 2 ^ 26 + (a4 + a3 / 2 ^ 26) / 2 ^ 26 * 2 ^ 2 % 2 ^ 64) % 2 ^ 64 =
      5 * ((a4 + a3 / 2 ^ 26) / 2 ^ 26) := by omega
  have f0 := Nat.mod_eq_of_lt (show a0 % 2 ^ 26 + 5 * ((a4 + a3 / 2 ^ 26) / 2 ^ 26) < 2 ^ 64 by omega)
  have f3 := Nat.mod_eq_of_lt (show a3 % 2 ^ 26 + (a2 + (a1 + a0 / 2 ^ 26) / 2 ^ 26) / 2 ^ 26 < 2 ^ 64 by omega)
  have g1 := Nat.mod_eq_of_lt (show (a1 + a0 / 2 ^ 26) % 2 ^ 26 +
    (a0 % 2 ^ 26 + 5 * ((a4 + a3 / 2 ^ 26) / 2 ^ 26)) / 2 ^ 26 < 2 ^ 64 by omega)
  have g4 := Nat.mod_eq_of_lt (show (a4 + a3 / 2 ^ 26) % 2 ^ 26 +
    (a3 % 2 ^ 26 + (a2 + (a1 + a0 / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26 < 2 ^ 64 by omega)
  simp only [e1, e4, e2, c4, f0, f3, g1, g4, and_self]

/-- `reduce_neon` is `red` in each half, its low words packed together. -/
theorem reduce_eq (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : V) :
    reduce_neon (Std.Array.make 5#usize [(a0, b0), (a1, b1), (a2, b2), (a3, b3), (a4, b4)]) mask64 =
      let r := red a0 a1 a2 a3 a4
      let s := red b0 b1 b2 b3 b4
      ok (Std.Array.make 5#usize [uzp r.1 s.1, uzp r.2.1 s.2.1, uzp r.2.2.1 s.2.2.1, uzp r.2.2.2.1 s.2.2.2.1,
        uzp r.2.2.2.2 s.2.2.2.2]) := by
  simp only [reduce_neon, ix0, ix1, ix2, ix3, ix4, srl_eq, sll_eq, add_eq, and64_eq, cast_eq, uzp_eq, bind_ok, red,
    uncurry_apply_pair]

theorem reduce_spec (d : Std.Array W 5#usize) (hd : ∀ j < 4, Cols (wide d j)) :
    reduce_neon d mask64 ⦃ r => ∀ j < 4, ∀ i < 5, lane r j i = carry (wide d j) i ⦄ := by
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, rfl⟩ := arr5 d
  rw [reduce_eq]
  simp only [WP.spec_ok]
  intro j hj
  have hc := hd j hj
  have hl := (rind.spec.poly1305.carry_spec hc).1
  have e : carry (wide (Std.Array.make 5#usize [(a0, b0), (a1, b1), (a2, b2), (a3, b3), (a4, b4)]) j) =
      carry (five (D (a0, b0) j) (D (a1, b1) j) (D (a2, b2) j) (D (a3, b3) j) (D (a4, b4) j)) :=
    carry_congr (cases5 (wx0 ..) (wx1 ..) (wx2 ..) (wx3 ..) (wx4 ..))
  have hc' := Cols_congr (d := five (D (a0, b0) j) (D (a1, b1) j) (D (a2, b2) j) (D (a3, b3) j) (D (a4, b4) j))
    (cases5 (wx0 ..).symm (wx1 ..).symm (wx2 ..).symm (wx3 ..).symm (wx4 ..).symm) hc
  rw [e] at hl ⊢
  have l0 := hl 0 (by omega); have l1 := hl 1 (by omega); have l2 := hl 2 (by omega)
  have l3 := hl 3 (by omega); have l4 := hl 4 (by omega)
  by_cases h : j < 2
  · simp only [D_lo _ h] at hc' l0 l1 l2 l3 l4 ⊢
    obtain ⟨r0, r1, r2, r3, r4⟩ := red_spec a0 a1 a2 a3 a4 h hc'
    apply cases5 <;> simp only [lx0, lx1, lx2, lx3, lx4, L32_uzp _ _ hj, D_lo _ h, r0, r1, r2, r3, r4] <;>
      exact Nat.mod_eq_of_lt (by omega)
  · obtain ⟨i, rfl⟩ : ∃ i, j = 2 + i := ⟨j - 2, by omega⟩
    simp only [D_hi] at hc' l0 l1 l2 l3 l4 ⊢
    obtain ⟨r0, r1, r2, r3, r4⟩ := red_spec b0 b1 b2 b3 b4 (by omega : i < 2) hc'
    apply cases5 <;> simp only [lx0, lx1, lx2, lx3, lx4, L32_uzp _ _ hj, D_hi, r0, r1, r2, r3, r4] <;>
      exact Nat.mod_eq_of_lt (by omega)

/-! ## Loads and stores -/

/-- `vshrq_n_u32`, `vsliq_n_u32`. -/
def srl32 (n : Std.I32) (a : V) : V := ofLanes32 fun i => lane32 a i >>> n.bv.toNat
def sli (n : Std.I32) (a b : V) : V :=
  ofLanes32 fun i => (lane32 b i <<< (n.bv.toNat % 32)) ||| BitVec.ofNat 32 ((lane32 a i).toNat % 2 ^ (n.bv.toNat % 32))

theorem srl32_eq (n : Std.I32) (a : V) :
    core.core_arch.arm_shared.neon.generated.vshrq_n_u32 n a = ok (srl32 n a) := rfl
theorem sli_eq (n : Std.I32) (a b : V) :
    core.core_arch.arm_shared.neon.generated.vsliq_n_u32 n a b = ok (sli n a b) := rfl

theorem L32_srl (n : Std.I32) (m : Nat) (a : V) {k : Nat} (hk : k < 4) (h : n.bv.toNat = m) :
    L32 (srl32 n a) k = L32 a k / 2 ^ m := by
  rw [srl32, L32_of _ hk, BitVec.toNat_ushiftRight, h, Nat.shiftRight_eq_div_pow]; rfl

theorem L32_sli (n : Std.I32) (m : Nat) (a b : V) {k : Nat} (hk : k < 4) (h : n.bv.toNat % 32 = m) (hm : m < 32) :
    L32 (sli n a b) k = L32 b k * 2 ^ m % 2 ^ 32 + L32 a k % 2 ^ m := by
  have hl : L32 a k % 2 ^ m < 2 ^ m := Nat.mod_lt _ (by positivity)
  have hp : (2 : Nat) ^ m < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) hm
  have hs : L32 b k * 2 ^ m % 2 ^ 32 = (L32 b k % 2 ^ (32 - m)) <<< m := by
    rw [show (2 : Nat) ^ 32 = 2 ^ (32 - m) * 2 ^ m by rw [← pow_add]; congr 1; omega, Nat.mul_mod_mul_right,
      Nat.shiftLeft_eq]
  rw [sli, L32_of _ hk, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, h, Nat.shiftLeft_eq]
  change L32 b k * 2 ^ m % 2 ^ 32 ||| L32 a k % 2 ^ m % 2 ^ 32 = _
  rw [Nat.mod_eq_of_lt (lt_trans hl hp), hs, ← Nat.shiftLeft_add_eq_or_of_lt hl]

theorem lane32_and (a b : V) (i : Nat) : lane32 (a &&& b) i = lane32 a i &&& lane32 b i := by
  apply BitVec.eq_of_getLsbD_eq
  intro c hc
  simp [lane32, hc]

theorem lane32_or (a b : V) (i : Nat) : lane32 (a ||| b) i = lane32 a i ||| lane32 b i := by
  apply BitVec.eq_of_getLsbD_eq
  intro c hc
  simp [lane32, hc]

theorem L32_mask (a : V) {k : Nat} (hk : k < 4) : L32 (a &&& mask) k = L32 a k % 2 ^ 26 := by
  rw [L32, lane32_and, rind.select.lane32_ofLanes32 _ hk, BitVec.toNat_and,
    show (0x3ffffff#u32 : U32).bv.toNat = 2 ^ 26 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  rfl

theorem L32_hibit (a : V) {k : Nat} (hk : k < 4) : L32 (a ||| hibit) k = L32 a k ||| 2 ^ 24 := by
  rw [L32, lane32_or, rind.select.lane32_ofLanes32 _ hk, BitVec.toNat_or,
    show (0x1000000#u32 : U32).bv.toNat = 2 ^ 24 by decide]
  rfl

/-- A block's four words, of the two 64-bit ones `blockLimbs` cuts. -/
theorem ld4_spec (b : List U8) (n : Nat) (hb : n + 64 ≤ b.length) {k : Nat} (hk : k < 4) :
    leNum ((((bvs b).drop n).drop (16 * k)).take 8) = L32 (ld4 b n 0) k + 2 ^ 32 * L32 (ld4 b n 1) k ∧
      leNum ((((bvs b).drop n).drop (16 * k + 8)).take 8) = L32 (ld4 b n 2) k + 2 ^ 32 * L32 (ld4 b n 3) k := by
  have e : ((b.drop (n + 16 * k)).take 16).map (·.bv) =
      (((bvs b).drop n).drop (16 * k)).take 8 ++ (((bvs b).drop n).drop (16 * k + 8)).take 8 := by
    rw [show (16 : Nat) = 8 + 8 from rfl, List.take_add, List.drop_drop, List.map_append]
    simp only [bvs, List.map_take, List.map_drop, List.drop_drop, Nat.add_assoc]
  have hl : ((((bvs b).drop n).drop (16 * k)).take 8).length = 8 := by simp [length_bvs]; omega
  have h0 := rind.spec.poly1305.leNum_take8_lt (((bvs b).drop n).drop (16 * k))
  have h1 := rind.spec.poly1305.leNum_take8_lt (((bvs b).drop n).drop (16 * k + 8))
  have t : (loadBytes ((b.drop (n + 16 * k)).take 16)).toNat =
      leNum ((((bvs b).drop n).drop (16 * k)).take 8) +
        2 ^ 64 * leNum ((((bvs b).drop n).drop (16 * k + 8)).take 8) := by
    rw [loadBytes, rind.vale.leBytesToQuad32, BitVec.toNat_setWidth, rind.spec.toNat_fromLEBytes, e]
    show leNum _ % _ = _
    rw [rind.spec.poly1305.leNum_append, hl, show (256 : Nat) ^ 8 = 2 ^ 64 by norm_num]
    exact Nat.mod_eq_of_lt (by omega)
  simp only [ld4, L32_of _ hk, lane32, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, t]
  omega

/-- `load_4blocks_neon` cuts each lane's block into limbs. -/
theorem load4_spec (b : List U8) (n : Nat) (hb : n + 64 ≤ b.length) :
    load4 b n mask hibit ⦃ m => ∀ k < 4, ∀ i < 5, lane m k i = blockLimbs ((bvs b).drop n) k i ⦄ := by
  have e : load4 b n mask hibit = ok (Std.Array.make 5#usize [ld4 b n 0 &&& mask,
      sli 6#i32 (srl32 26#i32 (ld4 b n 0)) (ld4 b n 1) &&& mask,
      sli 12#i32 (srl32 20#i32 (ld4 b n 1)) (ld4 b n 2) &&& mask,
      sli 18#i32 (srl32 14#i32 (ld4 b n 2)) (ld4 b n 3) &&& mask,
      srl32 8#i32 (ld4 b n 3) ||| hibit]) := by
    simp only [load4, and32_eq, or32_eq, srl32_eq, sli_eq, bind_ok]
  rw [e, WP.spec_ok]
  intro k hk
  obtain ⟨hl, hh⟩ := ld4_spec b n hb hk
  have b0 := L32_lt (ld4 b n 0) k; have b1 := L32_lt (ld4 b n 1) k
  have b2 := L32_lt (ld4 b n 2) k; have b3 := L32_lt (ld4 b n 3) k
  simp only [blockLimbs, hl, hh]
  apply cases5 <;>
    simp only [lx0, lx1, lx2, lx3, lx4, five, L32_mask _ hk, L32_hibit _ hk,
      L32_srl 26#i32 26 _ hk (by decide), L32_srl 20#i32 20 _ hk (by decide), L32_srl 14#i32 14 _ hk (by decide),
      L32_srl 8#i32 8 _ hk (by decide), L32_sli 6#i32 6 _ _ hk (by decide) (by decide),
      L32_sli 12#i32 12 _ _ hk (by decide) (by decide), L32_sli 18#i32 18 _ _ hk (by decide) (by decide)]
  · omega
  · omega
  · omega
  · omega
  · rw [rind.spec.poly1305.or_hibit _ (by omega)]; omega

/-- The limbs of a key power. -/
def limbs (k : Std.Array U32 5#usize) : Nat → Nat := fun i => (k.val[i]!).val

theorem L32_loadWords (a : Std.Array U32 4#usize) {k : Nat} (hk : k < 4) : L32 (loadWords a) k = (a.val[k]!).val := by
  rw [loadWords, L32_of _ hk, UScalar.bv_toNat]

theorem times5 (x : U32) (h : x.val < 2 ^ 26) : (core.num.U32.wrapping_mul x 5#u32).val = 5 * x.val := by
  have : (core.num.U32.wrapping_mul x 5#u32).val = x.val * 5 % 2 ^ 32 := by
    simp [U32.size_def, U32.numBits_def]
  rw [this]; omega

theorem pack_spec (r : Std.Array U32 5#usize) (hr : Tight (limbs r)) : Key (pack r) (limbs r) := by
  have h1 := times5 _ (hr 1 (by omega)); have h2 := times5 _ (hr 2 (by omega))
  have h3 := times5 _ (hr 3 (by omega)); have h4 := times5 _ (hr 4 (by omega))
  refine ⟨hr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [pack, L32_loadWords _ (by omega)] <;>
    simp only [Std.Array.make_val, List.getElem!_cons_zero, List.getElem!_cons_succ, limbs, h1, h2, h3, h4]

/-- Lane `j` of the state in memory. -/
def stateLane (st : Std.Array (Std.Array U32 4#usize) 5#usize) (j : Nat) : Nat → Nat :=
  fun i => ((st.val[i]!).val[j]!).val

theorem storeWords_spec (v : V) : ∀ k < 4, ((storeWords v).val[k]!).val = L32 v k := by
  apply cases4 <;> simp [storeWords, L32, ← UScalar.bv_toNat]

/-! ## Steps -/

/-- Lane by lane, the registers are loose and hold `l` modulo `p`. -/
def Inv (q : Std.Array V 5#usize) (l : Nat → Nat) : Prop :=
  ∀ k < 4, Loose (lane q k) ∧ value (lane q k) ≡ l k [MOD p]

theorem addLimbs_spec (d : Std.Array W 5#usize) (m : Std.Array V 5#usize)
    (hd : ∀ j < 4, ∀ i < 5, wide d j i < 2 ^ 60) :
    addLimbs d m ⦃ r => ∀ j < 4, ∀ i < 5, wide r j i = wide d j i + lane m j i ⦄ := by
  simp only [addLimbs, addw_eq, bind_ok, WP.spec_ok]
  intro j hj
  have h (i : Nat) (hi : i < 5) : (D d.val[i]! j + L32 m.val[i]! j) % 2 ^ 64 = wide d j i + lane m j i :=
    Nat.mod_eq_of_lt (by have := hd j hj i hi; have := L32_lt m.val[i]! j; simp only [wide] at *; omega)
  apply cases5 <;> simp only [wx0, wx1, wx2, wx3, wx4, D_addw _ _ hj]
  · exact h 0 (by omega)
  · exact h 1 (by omega)
  · exact h 2 (by omega)
  · exact h 3 (by omega)
  · exact h 4 (by omega)

theorem step8_spec (a b : KeyVec) (r8 r4 : Nat → Nat) (ha : Key a r8) (hb : Key b r4)
    (hR : value r8 ≡ value r4 * value r4 [MOD p]) (q : Std.Array V 5#usize) (c : Std.Array U8 128#usize)
    (l : Nat → Nat) (hq : Inv q l) :
    step8 a b mask hibit mask64 q c ⦃ r => Inv r (absorb (value r4) (absorb (value r4) l ((bvs c.val).take 64))
      ((bvs c.val).drop 64)) ⦄ := by
  have hl : c.val.length = 128 := c.property
  have b1 (k : Nat) (hk : k < 4) := rind.spec.poly1305.blockLimbs_spec ((bvs c.val).drop 0) k
    (by simp [length_bvs, hl]; omega)
  have b2 (k : Nat) (hk : k < 4) := rind.spec.poly1305.blockLimbs_spec ((bvs c.val).drop 64) k
    (by simp [length_bvs, hl]; omega)
  unfold step8
  apply WP.spec_bind (mul_5x5_spec q a r8 (fun j hj => (hq j hj).1) ha)
  intro d1 hd1
  apply WP.spec_bind (load4_spec c.val 0 (by omega))
  intro m1 hm1
  have lm (j : Nat) (hj : j < 4) : Tight (lane m1 j) := fun i hi => by rw [hm1 j hj i hi]; exact (b1 j hj).1 i hi
  apply WP.spec_bind (mac_5x5_spec d1 m1 b r4
    (fun j hj i hi => by
      rw [hd1 j hj i hi]; have := col_lt (hq j hj).1 ha.tight i hi; omega)
    (fun j hj => (lm j hj).to_loose) hb)
  intro d2 hd2
  apply WP.spec_bind (load4_spec c.val 64 (by omega))
  intro m2 hm2
  have ln (j : Nat) (hj : j < 4) : Tight (lane m2 j) := fun i hi => by rw [hm2 j hj i hi]; exact (b2 j hj).1 i hi
  apply WP.spec_bind (addLimbs_spec d2 m2
    (fun j hj i hi => by
      rw [hd2 j hj i hi, hd1 j hj i hi]
      have := col_lt (hq j hj).1 ha.tight i hi; have := col_lt (lm j hj).to_loose hb.tight i hi; omega))
  intro d3 hd3
  have f (j : Nat) (hj : j < 4) := rind.spec.poly1305.fused_cols (hq j hj).1 ha.tight (lm j hj) hb.tight (ln j hj)
  have e (j : Nat) (hj : j < 4) (i : Nat) (hi : i < 5) : wide d3 j i = col (lane q j) r8 i +
      col (lane m1 j) r4 i + lane m2 j i := by
    rw [hd3 j hj i hi, hd2 j hj i hi, hd1 j hj i hi]
  apply WP.spec_mono (reduce_spec d3 (fun j hj => Cols_congr (e j hj) (f j hj).1))
  intro r hr k hk
  obtain ⟨cl, cv⟩ := rind.spec.poly1305.carry_spec (f k hk).1
  have er (i : Nat) (hi : i < 5) := (hr k hk i hi).trans (congrFun (carry_congr (e k hk)) i)
  refine ⟨fun i hi => by rw [er i hi]; exact cl i hi, ?_⟩
  rw [rind.spec.poly1305.value_congr er]
  refine (cv.trans (f k hk).2).trans ?_
  rw [rind.spec.poly1305.value_congr (hm1 k hk), rind.spec.poly1305.value_congr (hm2 k hk), (b1 k hk).2, (b2 k hk).2,
    List.drop_zero, ← rind.spec.poly1305.quadBlock_take _ hk]
  exact ((((hq k hk).2.mul_right _).add_right _).add_right _).trans
    (rind.spec.poly1305.absorb_fused hR l _ _ _)

theorem step4_spec (b : KeyVec) (r4 : Nat → Nat) (hb : Key b r4) (q : Std.Array V 5#usize)
    (c : Std.Array U8 64#usize) (l : Nat → Nat) (hq : Inv q l) :
    step4 b mask hibit mask64 q c ⦃ r => Inv r (absorb (value r4) l (bvs c.val)) ⦄ := by
  have hl : c.val.length = 64 := c.property
  have b1 (k : Nat) (hk : k < 4) := rind.spec.poly1305.blockLimbs_spec ((bvs c.val).drop 0) k
    (by simp [length_bvs, hl]; omega)
  unfold step4
  apply WP.spec_bind (mul_5x5_spec q b r4 (fun j hj => (hq j hj).1) hb)
  intro d1 hd1
  apply WP.spec_bind (load4_spec c.val 0 (by omega))
  intro m1 hm1
  have lm (j : Nat) (hj : j < 4) : Tight (lane m1 j) := fun i hi => by rw [hm1 j hj i hi]; exact (b1 j hj).1 i hi
  apply WP.spec_bind (addLimbs_spec d1 m1
    (fun j hj i hi => by rw [hd1 j hj i hi]; have := col_lt (hq j hj).1 hb.tight i hi; omega))
  intro d2 hd2
  have f (j : Nat) (hj : j < 4) := rind.spec.poly1305.single_cols (hq j hj).1 hb.tight (lm j hj)
  have e (j : Nat) (hj : j < 4) (i : Nat) (hi : i < 5) : wide d2 j i = col (lane q j) r4 i + lane m1 j i := by
    rw [hd2 j hj i hi, hd1 j hj i hi]
  apply WP.spec_mono (reduce_spec d2 (fun j hj => Cols_congr (e j hj) (f j hj).1))
  intro r hr k hk
  obtain ⟨cl, cv⟩ := rind.spec.poly1305.carry_spec (f k hk).1
  have er (i : Nat) (hi : i < 5) := (hr k hk i hi).trans (congrFun (carry_congr (e k hk)) i)
  refine ⟨fun i hi => by rw [er i hi]; exact cl i hi, ?_⟩
  rw [rind.spec.poly1305.value_congr er]
  refine (cv.trans (f k hk).2).trans ?_
  rw [rind.spec.poly1305.value_congr (hm1 k hk), (b1 k hk).2, List.drop_zero]
  exact ((hq k hk).2.mul_right _).add_right _

/-- Every 64 bytes the kernel reads, in order. -/
def quads (cs : List (Std.Array U8 128#usize)) (c : Option (Std.Array U8 64#usize)) : List (List (BitVec 8)) :=
  cs.flatMap (fun c => [(bvs c.val).take 64, (bvs c.val).drop 64]) ++ c.toList.map fun c => bvs c.val

theorem steps_spec (a b : KeyVec) (r8 r4 : Nat → Nat) (ha : Key a r8) (hb : Key b r4)
    (hR : value r8 ≡ value r4 * value r4 [MOD p]) (cs : List (Std.Array U8 128#usize)) :
    ∀ (q : Std.Array V 5#usize) (l : Nat → Nat), Inv q l →
      cs.foldlM (step8 a b mask hibit mask64) q ⦃ r => Inv r (absorbAll (value r4) l
        (cs.flatMap fun c => [(bvs c.val).take 64, (bvs c.val).drop 64])) ⦄ := by
  induction cs with
  | nil => intro q l hq; exact (WP.spec_ok _).2 hq
  | cons c cs ih =>
    intro q l hq
    rw [List.foldlM_cons]
    apply WP.spec_bind (step8_spec a b r8 r4 ha hb hR q c l hq)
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
  have hb := pack_spec r4 h4
  unfold run
  simp only [core.core_arch.arm_shared.neon.generated.vdupq_n_u32,
    core.core_arch.arm_shared.neon.generated.vdupq_n_u64, bind_ok]
  have h0 : Inv (Std.Array.make 5#usize [loadWords st.val[0]!, loadWords st.val[1]!, loadWords st.val[2]!,
      loadWords st.val[3]!, loadWords st.val[4]!]) (fun j => value (stateLane st j)) := by
    intro k hk
    have e : ∀ i < 5, lane (Std.Array.make 5#usize [loadWords st.val[0]!, loadWords st.val[1]!,
        loadWords st.val[2]!, loadWords st.val[3]!, loadWords st.val[4]!]) k i = stateLane st k i := by
      apply cases5 <;> simp only [lx0, lx1, lx2, lx3, lx4, stateLane, L32_loadWords _ hk]
    exact ⟨fun i hi => by rw [e i hi]; exact hs _ hk i hi, by rw [rind.spec.poly1305.value_congr e]⟩
  apply WP.spec_bind (steps_spec _ _ _ _ (pack_spec r8 h8) hb hR cs.val _ _ h0)
  intro q hq
  have hlast : (match c with
      | none => ok q
      | some chunk4 => step4 (pack r4) mask hibit mask64 q chunk4) ⦃ r => Inv r (absorbAll (value (limbs r4))
        (fun j => value (stateLane st j)) (quads cs.val c)) ⦄ := by
    cases c with
    | none => simpa [quads] using hq
    | some c =>
      apply WP.spec_mono (step4_spec _ _ hb q c _ hq)
      intro r hr
      simpa [quads, absorbAll, List.foldl_append] using hr
  apply WP.spec_bind hlast
  intro r hr
  simp only [WP.spec_ok]
  intro j hj
  obtain ⟨hl, hv⟩ := hr j hj
  have e : ∀ i < 5, stateLane (Std.Array.make 5#usize [storeWords r.val[0]!, storeWords r.val[1]!,
      storeWords r.val[2]!, storeWords r.val[3]!, storeWords r.val[4]!]) j i = lane r j i := by
    apply cases5 <;> simp only [stateLane, Std.Array.make_val, List.getElem!_cons_zero, List.getElem!_cons_succ,
      storeWords_spec _ j hj, lane]
  refine ⟨fun i hi => by rw [e i hi]; exact hl i hi, ?_⟩
  rw [rind.spec.poly1305.value_congr e]
  exact hv

end rind.aarch64.poly1305x4
