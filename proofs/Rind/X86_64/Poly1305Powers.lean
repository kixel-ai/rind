module
public import Rind.X86_64.Poly1305Scalar
public import Rind.Poly1305Drivers
@[expose] public section

open Aeneas Aeneas.Std Result rind.spec.poly1305.simd
namespace rind.x86_64.poly_simd
open rind.x86_64.chacha20
open low.generic.poly1305_simd
open poly_scalar

abbrev Limbs := Std.Array U32 5#usize

def limbs (a : Limbs) : Lane :=
  ⟨(a.val[0]'(by simp)).val, (a.val[1]'(by simp)).val, (a.val[2]'(by simp)).val, (a.val[3]'(by simp)).val, (a.val[4]'(by simp)).val⟩

set_option maxHeartbeats 2000000 in
theorem mul26_spec (a b : Limbs) (ha : (limbs a).tight) (hb : (limbs b).tight) :
    mul26 a b ⦃ c => limbs c = ((limbs a).mul (limbs b)).normalize ⦄ := by
  unfold mul26 mul26.widen
  generalize hreveal : (low.ct.into_public (T := U64)) = reveal
  step*
  let z := (limbs a).mul (limbs b)
  have d : z.wide := by
    have h := tail_wide (tight_bounded ha) hb (m := ⟨0,0,0,0,0⟩) (by unfold Lane.tight; decide)
    simpa only [Lane.add, Nat.add_zero] using h
  have eq : (⟨d0.val, d1.val, d2.val, d3.val, d4.val⟩ : Lane) =
      ⟨z.x0 % 2^64, z.x1 % 2^64, z.x2 % 2^64, z.x3 % 2^64, z.x4 % 2^64⟩ := by
    simp only [z, limbs, Lane.mul, *, Std.Array.make, Std.Array.from_val,
      List.getElem_cons_zero, List.getElem_cons_succ, U32.cast_U64_val_eq,
      core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq,
      Nat.mod_add_mod, Nat.add_mod_mod, Nat.mul_mod_mod]
    simp only [show (5#u64).val = 5 from rfl, Nat.mul_comm _ 5, UScalar.size_UScalarTyU64, u64_size]
  have out : (⟨h02.val,h12.val,h21.val,h31.val,h41.val⟩ : Lane) = z.normalize := by
    have mask (x : U64) : (x &&& MASK26).val = x.val % B := by
      rw [UScalar.val_and, show MASK26.val = 2^26-1 by unfold MASK26; rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp only [wadd h12_post, h02_post, h11_post, h21_post, h31_post, h41_post, h01_post,
      h0_post, h1_post, h2_post, h3_post, h4_post, mask, wadd d02_post, wadd d01_post,
      wadd d12_post, wadd d22_post, wadd d32_post, wadd d42_post, wadd d11_post, wadd d21_post,
      wadd d31_post, wadd d41_post, wmul i55_post, wmul i61_post, show (5#u64).val = 5 from rfl,
      i50_post, i51_post, i52_post, i53_post, i54_post, i56_post, i57_post, i58_post, i59_post,
      i60_post, i62_post, Nat.shiftRight_eq_div_pow]
    clear * - eq d
    have small (x : Nat) (h : x < 2^64) : x % (2^64) = x := Nat.mod_eq_of_lt h
    simp only [Lane.mk.injEq, Lane.wide, B] at d eq
    obtain ⟨e0,e1,e2,e3,e4⟩ := eq
    simp (disch := omega) only [e0,e1,e2,e3,e4,small,Lane.normalize,Lane.sweep,Lane.fold,B]
    simp only [Nat.mul_comm _ 5]
  have ht : z.normalize.tight := mul_tight ha hb
  rw [← out] at ht
  simp only [Lane.tight, B] at ht
  subst reveal
  unfold low.ct.into_public
  step*
  rw [← out, i69_post, i70_post, i71_post, i72_post, i73_post]
  clear * - ht
  simp [limbs, Std.Array.make, UScalar.cast_val_eq]
  omega
end rind.x86_64.poly_simd
