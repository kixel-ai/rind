module
public import Rind.X86_64.Poly1305Powers
@[expose] public section

open Aeneas Aeneas.Std Result rind.spec.poly1305.simd
namespace rind.x86_64.poly_simd
open rind.x86_64.chacha20 low.generic.poly1305_simd poly_scalar

theorem cross_word (a b : BitVec 64) :
    ((a >>> 52) ||| (b <<< 12)).toNat = a.toNat / 2^52 + b.toNat % 2^52 * 2^12 := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have ha := a.isLt
  have h : b.toNat <<< 12 % 2 ^ 64 = (b.toNat % 2^52) <<< 12 := by
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]; omega
  rw [h, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq, Nat.add_comm]

theorem mask32 (x : U32) : (x &&& MASK26_U32).val = x.val % B := by
  rw [UScalar.val_and, show MASK26_U32.val = 2^26-1 by unfold MASK26_U32; rfl,
    Nat.and_two_pow_sub_one_eq_mod]

theorem powers_spec (r : Std.Array U64 2#usize) :
    compute_powers r ⦃ a b => (Keys.mk (limbs a) (limbs b)).Valid (wv r) ⦄ := by
  unfold compute_powers
  step*
  have hv : i9.val = i.val / 2^52 + i7.val % 2^52 * 2^12 := by
    rw [← UScalar.bv_toNat, i9_post1, i6_post1, i8_post1]
    exact cross_word _ _
  let l := Std.Array.make 5#usize [i2,i5,i11,i14,i17]
  have hr : wv r = i.val + 2^64 * i7.val := by
    unfold wv
    rw [i_post, i7_post, getElem!_pos _ _ (by simp), getElem!_pos _ _ (by simp)]
  have ht : wv r < 2^128 := by
    rw [hr]
    have ha := i.hBounds
    have hb := i7.hBounds
    simp only [UScalarTy.U64_numBits_eq] at *
    omega
  have hl : limbs l = unpack (wv r) := by
    rw [hr]
    have ha := i.hBounds
    have hb := i7.hBounds
    simp only [UScalarTy.U64_numBits_eq] at ha hb
    simp only [l, limbs, Std.Array.make, Std.Array.from_val, List.getElem_cons_zero,
      List.getElem_cons_succ, i2_post, i5_post, i11_post, i14_post, i17_post, mask32,
      i1_post, i4_post, i10_post, i13_post, i16_post, UScalar.cast_val_eq, UScalarTy.U32_numBits_eq,
      i3_post, i12_post, i15_post, hv, Nat.shiftRight_eq_div_pow, unpack, Lane.mk.injEq, B]
    omega
  have t : (limbs l).tight := hl.symm ▸ unpack_tight (by omega)
  apply WP.spec_bind (mul26_spec l l t t)
  intro r2 h2
  have t2 : (limbs r2).tight := h2.symm ▸ mul_tight t t
  apply WP.spec_bind (mul26_spec r2 r2 t2 t2)
  intro r4 h4
  have t4 : (limbs r4).tight := h4.symm ▸ mul_tight t2 t2
  apply WP.spec_bind (mul26_spec r4 r4 t4 t4)
  intro r8 h8
  apply (WP.spec_ok _).2
  change (Keys.mk (limbs r4) (limbs r8)).Valid (wv r)
  rw [h8, h4, h2]
  have h := powers t
  rw [show (limbs l).value = wv r by rw [hl, unpack_value]] at h
  exact h

end rind.x86_64.poly_simd
