module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.X86_64.Poly1305.Funs
public import Rind.X86_64.Poly1305Scalar
public import Rind.X86_64.Poly1305x4Kernel
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# `low::x86_64::poly1305::Unbounded` computes RFC 8439's tag

`unbounded_spec`: `new`, any list of `add_bytes` calls and `finish` return
`poly1305.mac` of the bytes in order, whether the CPU check picks the AVX2
path or the scalar one, given only that the check returns. The scalar path is
`Rind.X86_64.Poly1305Scalar`'s; `finish_any_spec` adds the message that ends
inside a block, which `process_last_block` pads.

`low::generic::poly1305_simd`'s `State` is proven here from its translation:
`compute_powers_spec` (`r^4` and `r^8`, every limb below `2^26`, so
`mul26`'s debug checks pass), `init_4lanes_spec` (the accumulator folded into
lane 0), `fold_loop_spec` (the lanes back into the accumulator) and
`add_bytes_simd_spec`, over any kernel that meets `Kernel`. `avx2_kernel` is
`Rind.X86_64.Poly1305x4Kernel`'s proof that `run_avx2`'s model does.

None of this is about time: the theorems say what is returned, not what a
branch or an address depends on.
-/

namespace rind.x86_64.poly_unbounded
open rind.x86_64.chacha20 rind.x86_64.poly1305
open rind.x86_64.poly_scalar
open rind.spec.poly1305 (leNum clamp padBlocks value Loose Tight five col quadBlock absorbAll horner hornerTo limbs26)
open rind.x86_64.poly1305x4 (stateLane limbs cases4 cases5 quads)
open chacha20.low.generic.poly1305 (Poly1305)
open low.generic.poly1305_simd

/-! ## Any message's last block -/

theorem leNum_replicate_zero (n : Nat) : leNum (List.replicate n (0#8)) = 0 := by
  simp [leNum]

/-- `process_last_block`'s buffer: the bytes, a one, and zeros. -/
theorem padded (l : List U8) (hl : l.length < 16) :
    ((List.replicate 16 0#u8).setSlice! 0 l).set l.length 1#u8 =
      l ++ 1#u8 :: List.replicate (15 - l.length) 0#u8 := by
  have e : List.replicate (16 - l.length) 0#u8 = 0#u8 :: List.replicate (15 - l.length) 0#u8 := by
    rw [show 16 - l.length = (15 - l.length) + 1 by omega, List.replicate_succ]
  have s : (List.replicate 16 0#u8).setSlice! 0 l = l ++ List.replicate (16 - l.length) 0#u8 := by
    simp only [List.setSlice!, List.length_replicate, Nat.sub_zero, List.take_zero, List.nil_append,
      Nat.zero_add, List.drop_replicate, Nat.min_eq_left (show l.length ≤ 16 by omega), List.take_length]
  rw [s, e, List.set_append_right _ _ le_rfl, Nat.sub_self, List.set_cons_zero]

theorem process_last_block_spec (p : Poly1305) (inp : Slice U8) (h16 : inp.length < 16)
    (hr : Clamped p.r) (hh : hv p.h < 5 * 2 ^ 128) :
    p.process_last_block inp ⦃ q => q.s = p.s ∧ hv q.h < 5 * 2 ^ 128 ∧
      hv q.h % poly1305.p = (hv p.h + leNum (bvs inp.val) + 2 ^ (8 * inp.length)) * wv p.r % poly1305.p ⦄ := by
  unfold chacha20.low.generic.poly1305.Poly1305.process_last_block
  step*
  have hl : inp.val.length = inp.length := rfl
  have hb : bytes2.val = inp.val ++ 1#u8 :: List.replicate (15 - inp.length) 0#u8 := by
    rw [bytes2_post, Std.Array.set_val_eq, s_post2, s1_post, Slice.len_val, Std.Array.repeat_val]
    exact padded inp.val h16
  have hm : i2.val + 2 ^ 64 * i3.val = leNum (bvs inp.val) + 2 ^ (8 * inp.length) := by
    have := leNum_bvs_halves bytes2.val 0 (by simp)
    rw [List.drop_zero, List.take_of_length_le (by simp)] at this
    rw [i2_post, i3_post, s2_post, s3_post, Array.val_to_slice]
    refine this.symm.trans ?_
    have e : bvs (inp.val ++ 1#u8 :: List.replicate (15 - inp.length) 0#u8) =
        bvs inp.val ++ 1#8 :: List.replicate (15 - inp.length) (0#8) := by
      simp only [bvs, List.map_append, List.map_cons, List.map_replicate]; rfl
    rw [hb, e, rind.spec.poly1305.leNum_append, rind.spec.poly1305.leNum_cons, leNum_replicate_zero,
      length_bvs, hl, show (256 : Nat) = 2 ^ 8 by norm_num, ← pow_mul]
    simp
  have hx : hv (Std.Array.make 3#usize [i2, i3, 0#u64]) = leNum (bvs inp.val) + 2 ^ (8 * inp.length) := by
    rw [← hm]; simp [hv, Std.Array.make_val]
  have hlt : leNum (bvs inp.val) + 2 ^ (8 * inp.length) < 2 ^ 128 := by
    have b2 := i2.hBounds; have b3 := i3.hBounds
    simp only [UScalarTy.U64_numBits_eq] at b2 b3
    rw [← hm]; omega
  have hrv : wv p.r < 2 ^ 124 := by unfold wv; have := hr.1; have := hr.2; omega
  unfold chacha20.low.generic.poly1305.Poly1305.process_block
  step with add_spec p.h _ (by rw [hx]; omega) as ⟨a1, ha1⟩
  step with mul_spec a1 p.r (by rw [ha1, hx]; omega) hr.1 hr.2 as ⟨a2, ha2⟩
  rw [ha2, ha1, hx, ← Nat.add_assoc]
  exact ⟨rind.spec.poly1305.reduce_lt (by omega) hrv, rind.spec.poly1305.reduce_mod _⟩

theorem finish_pending (p : Poly1305) (hu : p.bw.used > 0#usize) :
    p.finish = (do
      let s ← core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) p.bw.buffer { «end» := p.bw.used }
      let q ← p.process_last_block s
      Poly1305.finish { q with bw := { p.bw with used := 0#usize } }) := by
  unfold chacha20.low.generic.poly1305.Poly1305.finish
    chacha20.low.generic.blockwise.Blockwise.Insts.CoreCloneClone.clone
    chacha20.low.generic.blockwise.Blockwise.peek_remaining
  simp only [hu, ↓reduceIte, bind_ok, show ¬ (0#usize > 0#usize) by decide, Aeneas.Std.bind_assoc]

/-! ## Key powers -/

theorem cast32 (x : U64) : (UScalar.cast .U32 x).val = x.val % 2 ^ 32 := by
  simp [UScalar.cast_val_eq]

theorem u32_size : U32.size = 2 ^ 32 := by
  rw [U32.size_def, U32.numBits_def]; rfl

theorem cast_small {x : U64} (h : x.val < 2 ^ 26) : (UScalar.cast .U32 x).val = x.val := by
  rw [cast32]; omega

theorem mask32 (x : U32) : (x &&& MASK26_U32).val = x.val % 2 ^ 26 := by
  rw [UScalar.val_and, show MASK26_U32.val = 2 ^ 26 - 1 by simp [MASK26_U32], Nat.and_two_pow_sub_one_eq_mod]

theorem mask64 (x : U64) : (x &&& MASK26).val = x.val % 2 ^ 26 := by
  rw [UScalar.val_and, show MASK26.val = 2 ^ 26 - 1 by simp [MASK26], Nat.and_two_pow_sub_one_eq_mod]

theorem shr64 {x y : U64} {n : Nat} (h : y.val = x.val >>> n) : y.val = x.val / 2 ^ n := by
  rw [h, Nat.shiftRight_eq_div_pow]

theorem widen_spec (x : Std.Array U32 5#usize) :
    widen x ⦃ y => ∀ i < 5, (y.val[i]!).val = limbs x i ⦄ := by
  have hl : x.val.length = 5 := x.property
  unfold widen
  simp only [lift]
  step*
  apply cases5 <;> simp [limbs, Std.Array.make_val, *]

theorem times_five {x y : U64} {n : Nat} (h : y = core.num.U64.wrapping_mul x 5#u64) (hx : x.val = n)
    (hn : n < 2 ^ 26) : y.val = 5 * n := by
  rw [wmul h, hx, show (5#u64 : U64).val = 5 from rfl]; omega

theorem step26 {x a b : Nat} (h : x = (a + b / 2 ^ 26) % 2 ^ 64) (ha : a < 2 ^ 57) (hb : b < 2 ^ 58) :
    x = a + b / 2 ^ 26 ∧ x < 2 ^ 58 := by omega

theorem fold26 {x a b : Nat} (h : x = (a % 2 ^ 26 + b / 2 ^ 26 * 5 % 2 ^ 64) % 2 ^ 64) (hb : b < 2 ^ 58) :
    x = a % 2 ^ 26 + b / 2 ^ 26 * 5 ∧ x < 2 ^ 58 := by
  have hb' : b / 2 ^ 26 < 2 ^ 32 := by omega
  have ha : a % 2 ^ 26 < 2 ^ 26 := Nat.mod_lt _ (by norm_num)
  generalize b / 2 ^ 26 = c at *
  generalize a % 2 ^ 26 = d at *
  rw [Nat.mod_eq_of_lt (show c * 5 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)] at h
  omega

/-- `mul26`'s carries in the machine's wrapping arithmetic, none of which wraps. -/
theorem carries26 (d0 d1 d2 d3 d4 : Nat) (b0 : d0 < 2 ^ 57) (b1 : d1 < 2 ^ 57) (b2 : d2 < 2 ^ 57)
    (b3 : d3 < 2 ^ 57) (b4 : d4 < 5 * 2 ^ 52) {e1 e2 e3 e4 f0 f1 f2 f3 f4 g0 g1 : Nat}
    (E1 : e1 = (d1 + d0 / 2 ^ 26) % 2 ^ 64) (E2 : e2 = (d2 + e1 / 2 ^ 26) % 2 ^ 64)
    (E3 : e3 = (d3 + e2 / 2 ^ 26) % 2 ^ 64) (E4 : e4 = (d4 + e3 / 2 ^ 26) % 2 ^ 64)
    (F0 : f0 = (d0 % 2 ^ 26 + e4 / 2 ^ 26 * 5 % 2 ^ 64) % 2 ^ 64)
    (F1 : f1 = (e1 % 2 ^ 26 + f0 / 2 ^ 26) % 2 ^ 64) (F2 : f2 = (e2 % 2 ^ 26 + f1 / 2 ^ 26) % 2 ^ 64)
    (F3 : f3 = (e3 % 2 ^ 26 + f2 / 2 ^ 26) % 2 ^ 64) (F4 : f4 = (e4 % 2 ^ 26 + f3 / 2 ^ 26) % 2 ^ 64)
    (G0 : g0 = (f0 % 2 ^ 26 + f4 / 2 ^ 26 * 5 % 2 ^ 64) % 2 ^ 64)
    (G1 : g1 = (f1 % 2 ^ 26 + g0 / 2 ^ 26) % 2 ^ 64) :
    g1 < 2 ^ 26 ∧ limbs26 (g0 % 2 ^ 26) g1 (f2 % 2 ^ 26) (f3 % 2 ^ 26) (f4 % 2 ^ 26) ≡
      limbs26 d0 d1 d2 d3 d4 [MOD poly1305.p] := by
  have k := rind.spec.poly1305.carry_canonical d0 d1 d2 d3 d4 b0 b1 b2 b3 b4
  dsimp only at k
  have m (a : Nat) : a % 2 ^ 26 < 2 ^ 57 := lt_trans (Nat.mod_lt _ (by norm_num)) (by norm_num)
  obtain ⟨e, l1⟩ := step26 E1 b1 (lt_trans b0 (by norm_num))
  rw [← e] at k
  obtain ⟨e, l2⟩ := step26 E2 b2 l1
  rw [← e] at k
  obtain ⟨e, l3⟩ := step26 E3 b3 l2
  rw [← e] at k
  obtain ⟨e, l4⟩ := step26 E4 (lt_trans b4 (by norm_num)) l3
  rw [← e] at k
  obtain ⟨e, n0⟩ := fold26 F0 l4
  rw [← e] at k
  obtain ⟨e, n1⟩ := step26 F1 (m _) n0
  rw [← e] at k
  obtain ⟨e, n2⟩ := step26 F2 (m _) n1
  rw [← e] at k
  obtain ⟨e, n3⟩ := step26 F3 (m _) n2
  rw [← e] at k
  obtain ⟨e, n4⟩ := step26 F4 (m _) n3
  rw [← e] at k
  obtain ⟨e, o0⟩ := fold26 G0 n4
  rw [← e] at k
  obtain ⟨e, o1⟩ := step26 G1 (m _) o0
  rw [← e] at k
  exact k.2.2.2.2.2.2

/-- A key of any two tight factors' columns fits a word. -/
theorem cols26 {a b : Nat → Nat} (ha : Tight a) (hb : Tight b) :
    col a b 0 < 2 ^ 57 ∧ col a b 1 < 2 ^ 57 ∧ col a b 2 < 2 ^ 57 ∧ col a b 3 < 2 ^ 57 ∧
      col a b 4 < 5 * 2 ^ 52 := by
  obtain ⟨c0, c1, c2, c3, c4⟩ := rind.spec.poly1305.col_le (2 ^ 26 - 1) a b
    (fun i hi => by have := ha i hi; omega) hb
  norm_num at c0 c1 c2 c3 c4 ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem mul26_spec (a b : Std.Array U32 5#usize) (ha : Tight (limbs a)) (hb : Tight (limbs b)) :
    mul26 a b ⦃ c => Tight (limbs c) ∧ value (limbs c) ≡ value (limbs a) * value (limbs b) [MOD poly1305.p] ⦄ := by
  unfold mul26
  step with widen_spec a as ⟨a1, ha1⟩
  step with widen_spec b as ⟨b1, hb1⟩
  have hal : a1.val.length = 5 := a1.property
  have hbl : b1.val.length = 5 := b1.property
  have A0 := ha1 0 (by omega); have A1 := ha1 1 (by omega); have A2 := ha1 2 (by omega)
  have A3 := ha1 3 (by omega); have A4 := ha1 4 (by omega)
  have B0 := hb1 0 (by omega); have B1 := hb1 1 (by omega); have B2 := hb1 2 (by omega)
  have B3 := hb1 3 (by omega); have B4 := hb1 4 (by omega)
  rw [getElem!_pos _ _ (by omega)] at A0 A1 A2 A3 A4 B0 B1 B2 B3 B4
  clear ha1 hb1
  step* 94
  have m (y : U64) : (y &&& MASK26).val < 2 ^ 26 := by rw [mask64]; exact Nat.mod_lt _ (by norm_num)
  have K := by
    obtain ⟨c0, c1, c2, c3, c4⟩ := cols26 ha hb
    subst i_post i1_post i2_post i3_post i4_post i5_post i7_post i10_post i13_post i16_post
    have S1 := times_five s1_post B1 (hb 1 (by omega))
    have S2 := times_five s2_post B2 (hb 2 (by omega))
    have S3 := times_five s3_post B3 (hb 3 (by omega))
    have S4 := times_five s4_post B4 (hb 4 (by omega))
    have D0 : d0.val = col (limbs a) (limbs b) 0 := by
      refine Eq.trans ?_ (Nat.mod_eq_of_lt (lt_trans c0 (by norm_num : (2 : Nat) ^ 57 < 2 ^ 64)))
      simp only [wadd d0_post, wadd i15_post, wadd i12_post, wadd i9_post, wmul i6_post, wmul i8_post,
        wmul i11_post, wmul i14_post, wmul i17_post, Nat.add_mod_mod, Nat.mod_add_mod, A0, A1, A2, A3, A4,
        B0, S1, S2, S3, S4, col]
    have D1 : d1.val = col (limbs a) (limbs b) 1 := by
      refine Eq.trans ?_ (Nat.mod_eq_of_lt (lt_trans c1 (by norm_num : (2 : Nat) ^ 57 < 2 ^ 64)))
      simp only [wadd d1_post, wadd i24_post, wadd i22_post, wadd i20_post, wmul i18_post, wmul i19_post,
        wmul i21_post, wmul i23_post, wmul i25_post, Nat.add_mod_mod, Nat.mod_add_mod, A0, A1, A2, A3, A4,
        B0, B1, S2, S3, S4, col]
    have D2 : d2.val = col (limbs a) (limbs b) 2 := by
      refine Eq.trans ?_ (Nat.mod_eq_of_lt (lt_trans c2 (by norm_num : (2 : Nat) ^ 57 < 2 ^ 64)))
      simp only [wadd d2_post, wadd i32_post, wadd i30_post, wadd i28_post, wmul i26_post, wmul i27_post,
        wmul i29_post, wmul i31_post, wmul i33_post, Nat.add_mod_mod, Nat.mod_add_mod, A0, A1, A2, A3, A4,
        B0, B1, B2, S3, S4, col]
    have D3 : d3.val = col (limbs a) (limbs b) 3 := by
      refine Eq.trans ?_ (Nat.mod_eq_of_lt (lt_trans c3 (by norm_num : (2 : Nat) ^ 57 < 2 ^ 64)))
      simp only [wadd d3_post, wadd i40_post, wadd i38_post, wadd i36_post, wmul i34_post, wmul i35_post,
        wmul i37_post, wmul i39_post, wmul i41_post, Nat.add_mod_mod, Nat.mod_add_mod, A0, A1, A2, A3, A4,
        B0, B1, B2, B3, S4, col]
    have D4 : d4.val = col (limbs a) (limbs b) 4 := by
      refine Eq.trans ?_ (Nat.mod_eq_of_lt (lt_trans c4 (by norm_num : 5 * (2 : Nat) ^ 52 < 2 ^ 64)))
      simp only [wadd d4_post, wadd i48_post, wadd i46_post, wadd i44_post, wmul i42_post, wmul i43_post,
        wmul i45_post, wmul i47_post, wmul i49_post, Nat.add_mod_mod, Nat.mod_add_mod, A0, A1, A2, A3, A4,
        B0, B1, B2, B3, B4, col]
    have F0 := wadd d01_post
    rw [h0_post, mask64, wmul i55_post, shr64 i54_post] at F0
    have G0 := wadd d02_post
    rw [h01_post, mask64, wmul i61_post, shr64 i60_post] at G0
    have r := carries26 (e1 := d11.val) (e2 := d21.val) (e3 := d31.val) (e4 := d41.val) (f0 := d01.val)
      (f1 := d12.val) (f2 := d22.val) (f3 := d32.val) (f4 := d42.val) (g0 := d02.val) (g1 := h12.val)
      d0.val d1.val d2.val d3.val d4.val (D0 ▸ c0) (D1 ▸ c1) (D2 ▸ c2) (D3 ▸ c3) (D4 ▸ c4)
      (by rw [wadd d11_post, shr64 i50_post]) (by rw [wadd d21_post, shr64 i51_post])
      (by rw [wadd d31_post, shr64 i52_post]) (by rw [wadd d41_post, shr64 i53_post]) F0
      (by rw [wadd d12_post, shr64 i56_post, h1_post, mask64])
      (by rw [wadd d22_post, shr64 i57_post, h2_post, mask64])
      (by rw [wadd d32_post, shr64 i58_post, h3_post, mask64])
      (by rw [wadd d42_post, shr64 i59_post, h4_post, mask64]) G0
      (by rw [wadd h12_post, shr64 i62_post, h11_post, mask64])
    rw [D0, D1, D2, D3, D4, ← mask64 d02, ← mask64 d22, ← mask64 d32, ← mask64 d42,
      ← h02_post, ← h21_post, ← h31_post, ← h41_post] at r
    exact r
  have t0 : h02.val < 2 ^ 26 := h02_post ▸ m _
  have t2 : h21.val < 2 ^ 26 := h21_post ▸ m _
  have t3 : h31.val < 2 ^ 26 := h31_post ▸ m _
  have t4 : h41.val < 2 ^ 26 := h41_post ▸ m _
  clear * - K t0 t2 t3 t4
  obtain ⟨t1, hv⟩ := K
  simp only [low.ct.into_public, bind_ok]
  step as ⟨one, h1⟩
  have h1' : one.val = 2 ^ 26 := by rw [h1]; simp [u64_size]
  have lt {y : U64} (h : y.val < 2 ^ 26) : y < one := show y.val < one.val by rw [h1']; exact h
  simp only [massert, lt t0, lt t1, lt t2, lt t3, lt t4, ↓reduceIte, lift, bind_ok, WP.spec_ok]
  have q0 := cast_small t0; have q1 := cast_small t1; have q2 := cast_small t2
  have q3 := cast_small t3; have q4 := cast_small t4
  refine ⟨cases5 (q0.trans_lt t0) (q1.trans_lt t1) (q2.trans_lt t2) (q3.trans_lt t3) (q4.trans_lt t4), ?_⟩
  refine Nat.ModEq.trans ?_ (hv.trans (rind.spec.poly1305.value_col _ _))
  rw [← q0, ← q1, ← q2, ← q3, ← q4]
  exact Nat.ModEq.refl _

/-! ## Words and limbs -/

theorem mask_cast (x : U64) : ((UScalar.cast .U32 x) &&& MASK26_U32).val = x.val % 2 ^ 26 := by
  rw [mask32, cast32]; omega

theorem shl64 {x y : U64} {n : Nat} (h : y.val = x.val <<< n % U64.size) : y.val = x.val * 2 ^ n % 2 ^ 64 := by
  rw [h, Nat.shiftLeft_eq, u64_size]

/-- Two words' low 120 bits in limbs. -/
theorem cut (lo hi : Nat) :
    limbs26 (lo % 2 ^ 26) (lo / 2 ^ 26 % 2 ^ 26) (lo / 2 ^ 52 + hi % 2 ^ 14 * 2 ^ 12)
      (hi / 2 ^ 14 % 2 ^ 26) (hi / 2 ^ 40) = lo + 2 ^ 64 * hi := by
  simp only [limbs26]; omega

theorem compute_powers_spec (r : Std.Array U64 2#usize) :
    compute_powers r ⦃ r4 r8 => Tight (limbs r4) ∧ Tight (limbs r8) ∧
      value (limbs r4) ≡ wv r ^ 4 [MOD poly1305.p] ∧
      value (limbs r8) ≡ value (limbs r4) * value (limbs r4) [MOD poly1305.p] ⦄ := by
  unfold compute_powers
  have hl : r.val.length = 2 := r.property
  step* 18
  have r1 : Tight (limbs (Std.Array.make 5#usize [i2, i5, i11, i14, i17])) ∧
      value (limbs (Std.Array.make 5#usize [i2, i5, i11, i14, i17])) = wv r := by
    have b0 := i.hBounds
    have b1 := i7.hBounds
    simp only [UScalarTy.U64_numBits_eq] at b0 b1
    have v0 : i2.val = i.val % 2 ^ 26 := by rw [i2_post, i1_post, mask_cast]
    have v1 : i5.val = i.val / 2 ^ 26 % 2 ^ 26 := by rw [i5_post, i4_post, mask_cast, shr64 i3_post]
    have v2 : i11.val = i.val / 2 ^ 52 + i7.val % 2 ^ 14 * 2 ^ 12 := by
      rw [i11_post, i10_post, mask_cast, i9_post, UScalar.val_or, shr64 i6_post, shl64 i8_post,
        rind.spec.poly1305.or_middle _ _ b0]
    have v3 : i14.val = i7.val / 2 ^ 14 % 2 ^ 26 := by rw [i14_post, i13_post, mask_cast, shr64 i12_post]
    have v4 : i17.val = i7.val / 2 ^ 40 := by
      rw [i17_post, i16_post, mask_cast, shr64 i15_post]; omega
    refine ⟨cases5 ?_ ?_ ?_ ?_ ?_, ?_⟩
    · show i2.val < _; rw [v0]; omega
    · show i5.val < _; rw [v1]; omega
    · show i11.val < _; rw [v2]; omega
    · show i14.val < _; rw [v3]; omega
    · show i17.val < _; rw [v4]; omega
    · show limbs26 i2.val i5.val i11.val i14.val i17.val = _
      rw [v0, v1, v2, v3, v4, cut, wv, i_post, i7_post, getElem!_pos _ _ (by omega),
        getElem!_pos _ _ (by omega)]
  step with mul26_spec _ _ r1.1 r1.1 as ⟨r2, t2, v2⟩
  step with mul26_spec _ _ t2 t2 as ⟨r4, t4, v4⟩
  step with mul26_spec _ _ t4 t4 as ⟨r8, t8, v8⟩
  refine ⟨t4, t8, ?_, v8⟩
  rw [r1.2] at v2
  refine v4.trans ((v2.mul v2).trans ?_)
  rw [show wv r ^ 4 = wv r * wv r * (wv r * wv r) by ring]

/-! ## The lanes back into the accumulator -/

theorem u128_size : U128.size = 2 ^ 128 := by
  rw [U128.size_def, U128.numBits_def]; rfl

theorem wadd128 {x y z : U128} (h : z = core.num.U128.wrapping_add x y) : z.val = (x.val + y.val) % 2 ^ 128 := by
  subst h; simp [u128_size]

/-- A 128-bit `overflowing_add` as a sum word and a carry. -/
theorem ovf128 {x y z : U128} {c : Bool}
    (h : if x.val + y.val > UScalar.max UScalarTy.U128 then z.val + U128.size = x.val + y.val ∧ c = true
      else z.val = x.val + y.val ∧ c = false) :
    z.val + 2 ^ 128 * c.toNat = x.val + y.val ∧ z.val < 2 ^ 128 := by
  have := z.hBounds
  simp only [UScalar.max, UScalarTy.numBits, u128_size] at h this
  split_ifs at h <;> obtain ⟨h, rfl⟩ := h <;> simp <;> omega

@[local step]
theorem from128_32 (x : U32) : lift (core.convert.num.FromU128U32.from x) ⦃ y => y.val = x.val ⦄ := by
  simp [lift, core.convert.num.FromU128U32.from_val_eq]

@[local step]
theorem from128_64 (x : U64) : lift (core.convert.num.FromU128U64.from x) ⦃ y => y.val = x.val ⦄ := by
  simp [lift, core.convert.num.FromU128U64.from_val_eq]

@[local step]
theorem from64_32 (x : U32) : lift (core.convert.num.FromU64U32.from x) ⦃ y => y.val = x.val ⦄ := by
  simp [lift, core.convert.num.FromU64U32.from_val_eq]

@[local step]
theorem from64_bool (b : Bool) : lift (core.convert.num.FromU64Bool.from b) ⦃ y => y.val = b.toNat ⦄ := by
  cases b <;> simp [lift, core.convert.num.FromU64Bool.from]

/-- Two 64-bit words as one of 128. -/
theorem or_words (lo hi : Nat) (hl : lo < 2 ^ 64) (hh : hi < 2 ^ 64) :
    lo ||| hi <<< 64 % 2 ^ 128 = lo + 2 ^ 64 * hi := by
  rw [Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega), Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hl,
    Nat.shiftLeft_eq]
  omega

theorem cast64 (x : U128) : (UScalar.cast .U64 x).val = x.val % 2 ^ 64 := by
  simp [UScalar.cast_val_eq]

theorem and3' (x : U64) : (x &&& 3#u64).val = x.val % 4 := by
  rw [UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 2

/-- A sum `s + 2^128 · t`, its carry `c` into the top word `k`, folded at
`2^130` in the machine's wrapping arithmetic. The low word is small where the
top one reaches 4. -/
theorem fold_sum {S k s t q f g c d x : Nat} (hk : k ≤ 9) (hc : c ≤ 1) (hd : d ≤ 1) (hs : s + 2 ^ 128 * c = S)
    (ht : t = (k + c) % 2 ^ 64) (hq : q = t / 4) (hx : x = q * 5 % 2 ^ 64) (hf : f + 2 ^ 128 * d = s + x)
    (hl : s < 2 ^ 128) (hl' : f < 2 ^ 128) (hg : g = (t % 4 + d) % 2 ^ 64) :
    f + 2 ^ 128 * g < 5 * 2 ^ 128 ∧ (g = 4 → f < 2 ^ 64) ∧ g ≤ 4 ∧
      f + 2 ^ 128 * g ≡ S + 2 ^ 128 * k [MOD poly1305.p] := by
  rw [Nat.mod_eq_of_lt (by omega)] at ht
  rw [Nat.mod_eq_of_lt (by omega)] at hx
  rw [Nat.mod_eq_of_lt (by omega)] at hg
  simp only [Nat.ModEq, poly1305.p]
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- A lane's limbs, the top one's low 24 bits carried over on their own. -/
theorem join {a0 a1 a2 a3 a4 x1 x2 x3 x4 s1 s2 s3 l c h : Nat} (h0 : a0 < 2 ^ 26 + 64) (h1 : a1 < 2 ^ 26 + 64)
    (h2 : a2 < 2 ^ 26 + 64) (h3 : a3 < 2 ^ 26 + 64) (h4 : a4 < 2 ^ 26 + 64) (e1 : x1 = a1 * 2 ^ 26 % 2 ^ 128)
    (e2 : x2 = a2 * 2 ^ 52 % 2 ^ 128) (e3 : x3 = a3 * 2 ^ 78 % 2 ^ 128)
    (e4 : x4 = a4 % 2 ^ 24 * 2 ^ 104 % 2 ^ 128) (f1 : s1 = (a0 + x1) % 2 ^ 128) (f2 : s2 = (s1 + x2) % 2 ^ 128)
    (f3 : s3 = (s2 + x3) % 2 ^ 128) (f4 : l + 2 ^ 128 * c = s3 + x4)
    (g : h = (a4 / 2 ^ 24 + c) % 2 ^ 64) : h ≤ 5 ∧ l + 2 ^ 128 * h = limbs26 a0 a1 a2 a3 a4 := by
  rw [Nat.mod_eq_of_lt (by omega)] at e1 e2 e3 e4 g
  rw [Nat.mod_eq_of_lt (by omega)] at f1
  rw [Nat.mod_eq_of_lt (by omega)] at f2
  rw [Nat.mod_eq_of_lt (by omega)] at f3
  simp only [limbs26]
  omega

theorem stateLane_eq (p : Std.Array (Std.Array U32 4#usize) 5#usize) {i j : Nat} (hi : i < p.val.length)
    (hj : j < (p.val[i]'hi).val.length) : ((p.val[i]'hi).val[j]'hj).val = stateLane p j i := by
  rw [stateLane, getElem!_pos p.val i hi, getElem!_pos _ j hj]

theorem lane_to_u128_hi_spec (p : Std.Array (Std.Array U32 4#usize) 5#usize) (lane : Usize) (hl : lane.val < 4)
    (hp : Loose (stateLane p lane.val)) :
    lane_to_u128_hi p lane ⦃ lo hi => hi.val ≤ 5 ∧ lo.val + 2 ^ 128 * hi.val = value (stateLane p lane.val) ⦄ := by
  unfold lane_to_u128_hi
  step*
  subst a_post a1_post a2_post a3_post a4_post i_post i1_post i2_post i3_post i4_post
  rw [stateLane_eq] at p0_post p1_post p2_post p3_post p4_post
  have m24 : i5.val = p4.val % 2 ^ 24 := by
    rw [i5_post, UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 24
  simp only [u128_size, Nat.shiftLeft_eq] at i6_post i8_post i10_post i11_post
  rw [p1_post] at i6_post
  rw [p2_post] at i8_post
  rw [p3_post] at i10_post
  rw [p4_lo_post, m24, p4_post] at i11_post
  have f1 := wadd128 i7_post
  rw [p0_post] at f1
  have g := wadd hi_post
  rw [shr64 p4_hi_post, p4_post, i12_post] at g
  exact join (hp 0 (by omega)) (hp 1 (by omega)) (hp 2 (by omega)) (hp 3 (by omega)) (hp 4 (by omega))
    i6_post i8_post i10_post i11_post f1 (wadd128 i9_post) (wadd128 s0123_post) (ovf128 lo128_post).1 g

theorem add_and_fold_spec (h : Std.Array U64 3#usize) (lo : U128) (hi : U64) (hh : hv h < 5 * 2 ^ 128)
    (h5 : hi.val ≤ 5) :
    add_and_fold h lo hi ⦃ h' => hv h' < 5 * 2 ^ 128 ∧
      hv h' ≡ hv h + (lo.val + 2 ^ 128 * hi.val) [MOD poly1305.p] ⦄ := by
  unfold add_and_fold
  have hl : h.val.length = 3 := h.property
  have b0 := (h.val[0]!).hBounds
  have b1 := (h.val[1]!).hBounds
  simp only [UScalarTy.U64_numBits_eq] at b0 b1
  step*
  rw [← getElem!_pos] at i_post i2_post i5_post
  obtain ⟨s, sl⟩ := ovf128 sum_lo_post
  obtain ⟨f, fl⟩ := ovf128 folded_lo_post
  simp only [u128_size] at i4_post
  rw [h_lo128_post, UScalar.val_or, i1_post, i4_post, i3_post, i_post, i2_post, or_words _ _ b0 b1] at s
  have k : h.val[2]!.val ≤ 4 := by unfold hv at hh; omega
  have e6 := wadd i6_post
  rw [i5_post, Nat.mod_eq_of_lt (by omega)] at e6
  have t := wadd sum_hi_post
  rw [e6, i7_post] at t
  have x := wmul i8_post
  rw [← i9_post] at x
  have g := wadd folded_hi_post
  rw [i10_post, and3', i11_post] at g
  obtain ⟨r1, -, -, r2⟩ := fold_sum (by omega) (Bool.toNat_le _) (Bool.toNat_le _) s t (shr64 q_post) x f sl fl g
  have e : hv h' = folded_lo.val + 2 ^ 128 * folded_hi.val := by
    have v0 : h'.val[0]! = i12 := by rw [h'_post, h2_post, h1_post]; simp [Std.Array.set_val_eq, hl]
    have v1 : h'.val[1]! = i14 := by rw [h'_post, h2_post, h1_post]; simp [Std.Array.set_val_eq, hl]
    have v2 : h'.val[2]! = folded_hi := by rw [h'_post, h2_post, h1_post]; simp [Std.Array.set_val_eq, hl]
    rw [hv, v0, v1, v2, i12_post, i14_post, cast64, cast64, i13_post, Nat.shiftRight_eq_div_pow]
    omega
  rw [e]
  refine ⟨r1, r2.trans ?_⟩
  rw [show h.val[0]!.val + 2 ^ 64 * h.val[1]!.val + lo.val + 2 ^ 128 * (h.val[2]!.val + hi.val) =
    hv h + (lo.val + 2 ^ 128 * hi.val) by unfold hv; ring]

/-! ## The first four blocks -/

@[local step]
theorem read32_spec (s : Slice U8) (h : s.length = 4) :
    read32 s ⦃ w => w.val = leNum (bvs s.val) ⦄ := by
  unfold read32
  step*
  rcases r with a | e
  · obtain ⟨ha, -⟩ := r_post
    simp only [core.result.Result.expect, bind_ok, WP.spec_ok]
    change (BitVec.fromLEBytes (List.map U8.bv a.val)).toNat = _
    rw [toNat_fromLEBytes, ha]
    simp [leNum, bvs, List.map_map, Function.comp_def]
  · exact absurd h r_post

/-- One limb of one lane written. -/
theorem put (p : Std.Array (Std.Array U32 4#usize) 5#usize) (i j : Usize) (x : U32) (hi : i.val < 5)
    (hj : j.val < 4) (a b : Nat) :
    stateLane (p.set i ((p.val[i.val]!).set j x)) b a =
      if a = i.val ∧ b = j.val then x.val else stateLane p b a := by
  have hp : p.val.length = 5 := p.property
  have hq : (p.val[i.val]!).val.length = 4 := (p.val[i.val]!).property
  simp only [stateLane, Std.Array.set_val_eq]
  by_cases ha : a = i.val
  · subst ha
    rw [getElem!_pos (p.val.set _ _) _ (by simp; omega), List.getElem_set_self, Std.Array.set_val_eq]
    by_cases hb : b = j.val
    · subst hb
      rw [getElem!_pos ((p.val[i.val]!).val.set _ _) _ (by simp; omega), List.getElem_set_self]; simp
    · simp [getElem!_def, hb]
  · simp [getElem!_def, ha]

/-- `put` as an indexed store leaves it. -/
theorem put' {p : Std.Array (Std.Array U32 4#usize) 5#usize} {i j : Usize} {x : U32} {n k m : Nat}
    {f : Std.Array U32 4#usize → Std.Array (Std.Array U32 4#usize) 5#usize} {s t : Std.Array U32 4#usize}
    {hn : k < p.val.length} (hi : i.val = k) (hk : k < 5) (hj : j.val = m) (hm : m < 4) (hf : f = p.set i)
    (hs : s = p.val[k]'hn) (ht : t = s.set j x) (hx : x.val = n) (a b : Nat) :
    stateLane (f t) b a = if a = k ∧ b = m then n else stateLane p b a := by
  subst hi hj
  rw [hf, ht, hs, ← hx, ← put p i j x hk hm, getElem!_pos p.val i.val hn]

/-- A block's number apart from `2^128`, which the kernel must not add in
unary. -/
theorem quadBlock_of {x : List (BitVec 8)} {j n : Nat} (h : leNum ((x.drop (16 * j)).take 16) = n) :
    quadBlock x j = n + 2 ^ 128 := by
  rw [quadBlock, h]

theorem value_five (a0 a1 a2 a3 a4 : Nat) : value (five a0 a1 a2 a3 a4) = limbs26 a0 a1 a2 a3 a4 := by
  simp only [value, five]

/-- A lane's top limb from its two halves. -/
theorem top {x h y z : Nat} (hx : x < 2 ^ 64) (hh : h ≤ 4) (hy : y = x / 2 ^ 40 % 2 ^ 32)
    (hz : z = (h % 2 ^ 32) <<< 24 % 2 ^ 32) : y ||| z = x / 2 ^ 40 + h * 2 ^ 24 := by
  have m : x / 2 ^ 40 < 2 ^ 24 := by omega
  rw [hy, hz, Nat.mod_eq_of_lt (show x / 2 ^ 40 < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show h < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show h <<< 24 < 2 ^ 32 by rw [Nat.shiftLeft_eq]; omega), Nat.or_comm,
    ← Nat.shiftLeft_add_eq_or_of_lt m, Nat.shiftLeft_eq, Nat.add_comm]

theorem zero_val : (0#usize : Usize).val = 0 := by simp
theorem one_val : (1#usize : Usize).val = 1 := by simp
theorem two_val : (2#usize : Usize).val = 2 := by simp
theorem three_val : (3#usize : Usize).val = 3 := by simp
theorem four_val : (4#usize : Usize).val = 4 := by simp

/-- All five limbs of one lane written. -/
theorem puts {p q0 q1 q2 q3 q4 : Std.Array (Std.Array U32 4#usize) 5#usize} {j x0 x1 x2 x3 x4 : Nat}
    (w0 : ∀ a b, stateLane q0 b a = if a = 0 ∧ b = j then x0 else stateLane p b a)
    (w1 : ∀ a b, stateLane q1 b a = if a = 1 ∧ b = j then x1 else stateLane q0 b a)
    (w2 : ∀ a b, stateLane q2 b a = if a = 2 ∧ b = j then x2 else stateLane q1 b a)
    (w3 : ∀ a b, stateLane q3 b a = if a = 3 ∧ b = j then x3 else stateLane q2 b a)
    (w4 : ∀ a b, stateLane q4 b a = if a = 4 ∧ b = j then x4 else stateLane q3 b a) :
    (∀ l, l ≠ j → ∀ i, stateLane q4 l i = stateLane p l i) ∧
      ∀ i < 5, stateLane q4 j i = five x0 x1 x2 x3 x4 i := by
  refine ⟨fun l hl i => ?_, cases5 ?_ ?_ ?_ ?_ ?_⟩
  · rw [w4, w3, w2, w1, w0]; simp [hl]
  all_goals rw [w4, w3, w2, w1, w0]; simp [five]

theorem init_loop_body_spec (b : Std.Array U8 64#usize) (it : core.ops.range.Range Usize)
    (p : Std.Array (Std.Array U32 4#usize) 5#usize) (hs : it.start.val < it.end.val) (he : it.end = 4#usize) :
    init_4lanes_loop.body b it p ⦃ r => ∃ it' q, r = .cont (it', q) ∧ it'.start.val = it.start.val + 1 ∧
      it'.end = 4#usize ∧ (∀ j < 4, j ≠ it.start.val → ∀ i < 5, stateLane q j i = stateLane p j i) ∧
      Tight (stateLane q it.start.val) ∧ value (stateLane q it.start.val) = quadBlock (bvs b.val) it.start.val ⦄ := by
  have he' : it.end.val = 4 := by rw [he]; rfl
  unfold init_4lanes_loop.body
  step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho', hst, hen⟩
  subst ho'
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨c, hc, hcl⟩
  have hcl' : c.length = 16 := by rw [hcl]; omega
  clear hcl
  step*
  have hj : it.start.val < 4 := by omega
  have hB : (bvs c.val).length = 16 := by rw [length_bvs]; exact hcl'
  have sl (a n : Nat) (l : List U8) : bvs (List.slice a (a + n) l) = ((bvs l).drop a).take n := by
    simp [List.slice, bvs, List.map_take, List.map_drop]
  have lt4 (l : List (BitVec 8)) : leNum (l.take 4) < 2 ^ 32 := by
    refine lt_of_lt_of_le (rind.spec.poly1305.leNum_lt _) ?_
    calc 256 ^ (l.take 4).length ≤ 256 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by simp)
      _ = 2 ^ 32 := by norm_num
  have x0 : i4.val = leNum ((bvs c.val).take 4) % 2 ^ 26 := by
    rw [i4_post, mask32, i3_post, s_post, sl 0 4, List.drop_zero]
  have x1 : i7.val = leNum (((bvs c.val).drop 3).take 4) / 2 ^ 2 % 2 ^ 26 := by
    rw [i7_post, mask32, i6_post, Nat.shiftRight_eq_div_pow, i5_post, s1_post, sl 3 4]
  have x2 : i10.val = leNum (((bvs c.val).drop 6).take 4) / 2 ^ 4 % 2 ^ 26 := by
    rw [i10_post, mask32, i9_post, Nat.shiftRight_eq_div_pow, i8_post, s2_post, sl 6 4]
  have x3 : i13.val = leNum (((bvs c.val).drop 9).take 4) / 2 ^ 6 % 2 ^ 26 := by
    rw [i13_post, mask32, i12_post, Nat.shiftRight_eq_div_pow, i11_post, s3_post, sl 9 4]
  have x4 : i17.val = leNum (((bvs c.val).drop 12).take 4) / 2 ^ 8 + 2 ^ 24 := by
    have e : i14.val = leNum (((bvs c.val).drop 12).take 4) := by
      rw [i14_post, s4_post, sl 12 4]
    have h16 : i16.val = 2 ^ 24 := by rw [i16_post, u32_size]; norm_num
    have := lt4 ((bvs c.val).drop 12)
    rw [i17_post, UScalar.val_or, i15_post, Nat.shiftRight_eq_div_pow, h16, e,
      rind.spec.poly1305.or_hibit _ (by omega)]
  obtain ⟨w, v⟩ := puts (put' zero_val (by norm_num) rfl hj index_mut_back_post a_post a1_post x0)
    (put' one_val (by norm_num) rfl hj index_mut_back1_post a2_post a3_post x1)
    (put' two_val (by norm_num) rfl hj index_mut_back2_post a4_post a5_post x2)
    (put' three_val (by norm_num) rfl hj index_mut_back3_post a6_post a7_post x3)
    (put' four_val (by norm_num) rfl hj index_mut_back4_post a8_post a9_post x4)
  obtain ⟨⟨t0, t1, t2, t3, t4⟩, hv⟩ := rind.spec.poly1305.read_limbs (bvs c.val) hB
  refine ⟨_, _, rfl, hst, hen.trans he, fun j _ hne i _ => w j hne i, fun i hi => ?_, ?_⟩
  · rw [v i hi]
    exact cases5 (P := fun i => five _ _ _ _ _ i < 2 ^ 26) t0 t1 t2 t3 t4 i hi
  · have e : leNum (((bvs b.val).drop (16 * it.start.val)).take 16) = leNum (bvs c.val) := by
      rw [hc, Array.val_to_slice, hi, show i2.val = it.start.val * 16 + 16 by omega, sl, Nat.mul_comm 16]
    rw [rind.spec.poly1305.value_congr v, quadBlock_of e, value_five, hv]

theorem init_loop_spec (b : Std.Array U8 64#usize) (p : Std.Array (Std.Array U32 4#usize) 5#usize) :
    init_4lanes_loop { start := 1#usize, «end» := 4#usize } b p ⦃ q =>
      (∀ i < 5, stateLane q 0 i = stateLane p 0 i) ∧
      ∀ j < 4, j ≠ 0 → Tight (stateLane q j) ∧ value (stateLane q j) = quadBlock (bvs b.val) j ⦄ := by
  unfold init_4lanes_loop
  apply loop.spec_decr_nat (fun x => 4 - x.1.start.val)
    (fun x => 1 ≤ x.1.start.val ∧ x.1.start.val ≤ 4 ∧ x.1.end = 4#usize ∧
      (∀ i < 5, stateLane x.2 0 i = stateLane p 0 i) ∧
      ∀ j < x.1.start.val, j ≠ 0 → Tight (stateLane x.2 j) ∧ value (stateLane x.2 j) = quadBlock (bvs b.val) j)
  · rintro ⟨it, q⟩ ⟨h1, h2, h3, h4, h5⟩
    simp only at h1 h2 h3 h4 h5 ⊢
    have h3' : it.end.val = 4 := by rw [h3]; rfl
    by_cases hlt : it.start.val < it.end.val
    · apply WP.spec_mono (init_loop_body_spec b it q hlt h3)
      rintro _ ⟨it', q', rfl, e1, e2, e3, e4, e5⟩
      simp only
      refine ⟨⟨by omega, by omega, e2, fun i hi => ?_, fun j hj hne => ?_⟩, by omega⟩
      · rw [e3 0 (by omega) (by omega) i hi, h4 i hi]
      · by_cases hjs : j = it.start.val
        · rw [hjs]; exact ⟨e4, e5⟩
        · have e := e3 j (by omega) hjs
          obtain ⟨t, v⟩ := h5 j (by omega) hne
          exact ⟨fun i hi => by rw [e i hi]; exact t i hi, by rw [rind.spec.poly1305.value_congr e, v]⟩
    · unfold init_4lanes_loop.body
      step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho', hit⟩
      subst ho'
      simp only [WP.spec_ok]
      exact ⟨h4, fun j hj hne => h5 j (by omega) hne⟩
  · exact ⟨by simp, by simp, rfl, fun _ _ => rfl, fun j hj hne => absurd (show j < 1 from hj) (by omega)⟩

/-- Limbs given one by one are loose. -/
theorem loose_five {a0 a1 a2 a3 a4 : Nat} (e0 : a0 < 2 ^ 26 + 64) (e1 : a1 < 2 ^ 26 + 64) (e2 : a2 < 2 ^ 26 + 64)
    (e3 : a3 < 2 ^ 26 + 64) (e4 : a4 < 2 ^ 26 + 64) : Loose (five a0 a1 a2 a3 a4) :=
  cases5 (P := fun i => five a0 a1 a2 a3 a4 i < 2 ^ 26 + 64) e0 e1 e2 e3 e4

theorem lane0_value {g lo mid : Nat} :
    value (five (lo % 2 ^ 26) (lo / 2 ^ 26 % 2 ^ 26) (lo / 2 ^ 52 + mid % 2 ^ 14 * 2 ^ 12)
      (mid / 2 ^ 14 % 2 ^ 26) (mid / 2 ^ 40 + g * 2 ^ 24)) = lo + 2 ^ 64 * mid + 2 ^ 128 * g := by
  rw [value_five]
  simp only [limbs26]
  omega

/-- Lane 0's top limb is at most `2^26`, as its low words are small where
`g`, the sum's top one, reaches 4. -/
theorem lane0_loose {g lo mid : Nat} (bl : lo < 2 ^ 64) (bm : mid < 2 ^ 64) (hg : g ≤ 4) (h4 : g = 4 → mid = 0) :
    Loose (five (lo % 2 ^ 26) (lo / 2 ^ 26 % 2 ^ 26) (lo / 2 ^ 52 + mid % 2 ^ 14 * 2 ^ 12)
        (mid / 2 ^ 14 % 2 ^ 26) (mid / 2 ^ 40 + g * 2 ^ 24)) :=
  loose_five (by omega) (by omega) (by omega) (by omega) (by omega)

/-- The first block as the two words `read64` reads. -/
theorem quadBlock_zero (b : Std.Array U8 64#usize) :
    quadBlock (bvs b.val) 0 =
      leNum (bvs (List.slice 0 8 b.val)) + 2 ^ 64 * leNum (bvs (List.slice 8 16 b.val)) + 2 ^ 128 := by
  have hl : b.val.length = 64 := b.property
  apply quadBlock_of
  refine Eq.trans ?_ (leNum_bvs_halves b.val 0 (by omega))
  simp only [bvs, List.map_take, List.map_drop, Nat.mul_zero]

theorem init_4lanes_spec (h : Std.Array U64 3#usize) (b : Std.Array U8 64#usize) (hh : hv h < 5 * 2 ^ 128) :
    init_4lanes h b ⦃ p => (∀ j < 4, Loose (stateLane p j)) ∧
      value (stateLane p 0) ≡ hv h + quadBlock (bvs b.val) 0 [MOD poly1305.p] ∧
      ∀ j < 4, j ≠ 0 → value (stateLane p j) ≡ quadBlock (bvs b.val) j [MOD poly1305.p] ⦄ := by
  unfold init_4lanes
  have hl : h.val.length = 3 := h.property
  have b0 := (h.val[0]!).hBounds
  have b1 := (h.val[1]!).hBounds
  simp only [UScalarTy.U64_numBits_eq] at b0 b1
  step*
  have c0 := b0_lo.hBounds
  have c1' := b0_hi.hBounds
  simp only [UScalarTy.U64_numBits_eq] at c0 c1'
  rw [← getElem!_pos] at i_post i2_post i8_post
  obtain ⟨s', sl⟩ := ovf128 sum_lo_post
  obtain ⟨f, fl⟩ := ovf128 lo128_post
  simp only [u128_size] at i4_post i7_post
  have hq : quadBlock (bvs b.val) 0 = b0_lo.val + 2 ^ 64 * b0_hi.val + 2 ^ 128 := by
    rw [b0_lo_post, b0_hi_post, s_post, s1_post, Array.val_to_slice]; exact quadBlock_zero b
  rw [h_lo128_post, UScalar.val_or, i1_post, i4_post, i3_post, i_post, i2_post, or_words _ _ b0 b1,
    b_lo128_post, UScalar.val_or, i5_post, i7_post, i6_post, or_words _ _ c0 c1'] at s'
  have k : h.val[2]!.val ≤ 4 := by unfold hv at hh; omega
  have e9 := wadd i9_post
  rw [i8_post, show (1#u64 : U64).val = 1 from rfl, Nat.mod_eq_of_lt (by omega)] at e9
  have t := wadd sum_hi_post
  rw [e9, i10_post] at t
  have x := wmul i11_post
  rw [← i12_post] at x
  have g := wadd hi_post
  rw [i13_post, and3', i14_post] at g
  obtain ⟨-, r4, r5, r6⟩ := fold_sum (by omega) (Bool.toNat_le _) (Bool.toNat_le _) s' t (shr64 q_post) x f sl fl g
  have elo : lo.val = lo128.val % 2 ^ 64 := by rw [lo_post, cast64]
  have emid : mid.val = lo128.val / 2 ^ 64 := by
    rw [mid_post, cast64, i15_post, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul fl)
  have bl : lo.val < 2 ^ 64 := elo ▸ Nat.mod_lt _ (by norm_num)
  have bm : mid.val < 2 ^ 64 := emid ▸ Nat.div_lt_of_lt_mul fl
  have x0 : i17.val = lo.val % 2 ^ 26 := by rw [i17_post, i16_post, mask_cast]
  have x1 : i20.val = lo.val / 2 ^ 26 % 2 ^ 26 := by rw [i20_post, i19_post, mask_cast, shr64 i18_post]
  have x2 : i25.val = lo.val / 2 ^ 52 + mid.val % 2 ^ 14 * 2 ^ 12 := by
    rw [i25_post, i24_post, mask_cast, i23_post, UScalar.val_or, shr64 i21_post, shl64 i22_post,
      rind.spec.poly1305.or_middle _ _ bl]
  have x3 : i28.val = mid.val / 2 ^ 14 % 2 ^ 26 := by rw [i28_post, i27_post, mask_cast, shr64 i26_post]
  have x4 : i33.val = mid.val / 2 ^ 40 + hi.val * 2 ^ 24 := by
    rw [i33_post, UScalar.val_or]
    exact top bm r5 (by rw [i30_post, cast32, shr64 i29_post]) (by rw [i32_post, i31_post, cast32, u32_size])
  obtain ⟨-, v⟩ := puts
    (put' zero_val (by norm_num) zero_val (by norm_num) index_mut_back_post a1_post a2_post x0)
    (put' one_val (by norm_num) zero_val (by norm_num) index_mut_back1_post a3_post a4_post x1)
    (put' two_val (by norm_num) zero_val (by norm_num) index_mut_back2_post a5_post a6_post x2)
    (put' three_val (by norm_num) zero_val (by norm_num) index_mut_back3_post a7_post a8_post x3)
    (put' four_val (by norm_num) zero_val (by norm_num) index_mut_back4_post a9_post a10_post x4)
  have l0 := lane0_loose bl bm r5 fun h => emid.trans (Nat.div_eq_of_lt (r4 h))
  have v0 := lane0_value (g := hi.val) (lo := lo.val) (mid := mid.val)
  rw [show lo.val + 2 ^ 64 * mid.val = lo128.val by rw [elo, emid]; exact Nat.mod_add_div _ _] at v0
  apply WP.spec_mono (init_loop_spec b _)
  rintro p ⟨z, w⟩
  have z' : ∀ i < 5, stateLane p 0 i = _ := fun i hi => (z i hi).trans (v i hi)
  refine ⟨fun j hj => ?_, ?_, fun j hj hne => by rw [(w j hj hne).2]⟩
  · by_cases hne : j = 0
    · subst hne; exact fun i hi => by rw [z' i hi]; exact l0 i hi
    · exact (w j hj hne).1.to_loose
  · rw [rind.spec.poly1305.value_congr z', v0, hq]
    refine r6.trans ?_
    rw [show h.val[0]!.val + 2 ^ 64 * h.val[1]!.val + (b0_lo.val + 2 ^ 64 * b0_hi.val) +
      2 ^ 128 * (h.val[2]!.val + 1) = hv h + (b0_lo.val + 2 ^ 64 * b0_hi.val + 2 ^ 128) by unfold hv; ring]

/-! ## The fold over the lanes -/

theorem fold_loop_spec (r : Std.Array U64 2#usize) (p : Std.Array (Std.Array U32 4#usize) 5#usize)
    (hr : Clamped r) (hp : ∀ j < 4, Loose (stateLane p j)) (h : Std.Array U64 3#usize) (h0 : hv h = 0) :
    State.add_bytes_simd_loop0 { start := 0#usize, «end» := 4#usize } r p h ⦃ h' => hv h' < 5 * 2 ^ 128 ∧
      hv h' ≡ horner (wv r) (fun j => value (stateLane p j)) [MOD poly1305.p] ⦄ := by
  unfold State.add_bytes_simd_loop0
  have hrv : wv r < 2 ^ 124 := by unfold wv; have := hr.1; have := hr.2; omega
  apply loop.spec_decr_nat (fun x => 4 - x.1.start.val)
    (fun x => x.1.start.val ≤ 4 ∧ x.1.end = 4#usize ∧ hv x.2 < 5 * 2 ^ 128 ∧
      hv x.2 ≡ hornerTo (wv r) (fun j => value (stateLane p j)) x.1.start.val [MOD poly1305.p])
  · rintro ⟨it, h⟩ ⟨h1, h2, h3, h4⟩
    simp only at h1 h2 h3 h4 ⊢
    have h2' : it.end.val = 4 := by rw [h2]; rfl
    unfold State.add_bytes_simd_loop0.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho', hst, hen⟩
      subst ho'
      have hj : it.start.val < 4 := by omega
      step with lane_to_u128_hi_spec p it.start hj (hp _ hj) as ⟨lo, hi, b, e⟩
      step with add_and_fold_spec h lo hi h3 b as ⟨a, ha, ea⟩
      step with mul_spec a r (by omega) hr.1 hr.2 as ⟨m, hm⟩
      refine ⟨by omega, by rw [hen, h2], ?_, ?_, by omega⟩
      · rw [hm]; exact rind.spec.poly1305.reduce_lt (by omega) hrv
      · rw [hm, hst]
        refine (rind.spec.poly1305.reduce_mod _).trans ?_
        rw [e] at ea
        exact (ea.trans (h4.add_right _)).mul_right _
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho', hit⟩
      subst ho'
      have e4 : it.start.val = 4 := by omega
      rw [e4, rind.spec.poly1305.hornerTo_four] at h4
      simp only [WP.spec_ok]
      exact ⟨h3, h4⟩
  · exact ⟨by simp, rfl, by rw [h0]; norm_num, by rw [h0]; exact Nat.ModEq.refl _⟩

/-! ## The hybrid state -/

/-- `r^4` and `r^8` in limbs the kernels multiply by. -/
def Powers (r : Nat) (r4 r8 : Std.Array U32 5#usize) : Prop :=
  Tight (limbs r4) ∧ Tight (limbs r8) ∧ value (limbs r4) ≡ r ^ 4 [MOD poly1305.p] ∧
    value (limbs r8) ≡ value (limbs r4) * value (limbs r4) [MOD poly1305.p]

/-- `s` has taken `msg` under `key`, and any key powers it caches are right. -/
def Holds (key msg : List (BitVec 8)) (s : State) : Prop :=
  Streaming key msg s.scalar ∧ (s.has_powers = true → Powers (clamp (leNum (key.take 16))) s.r4 s.r8)

/-- What `State::add_bytes` asks of a target's kernel: each lane absorbs its
blocks with `r^4`. -/
def Kernel {F : Type _} (inst : core.ops.function.FnOnce F ((Std.Array (Std.Array U32 4#usize) 5#usize) ×
    (Std.Array U32 5#usize) × (Std.Array U32 5#usize) × (Slice (Std.Array U8 128#usize)) ×
    (Option (Std.Array U8 64#usize))) (Std.Array (Std.Array U32 4#usize) 5#usize)) (kernel : F) : Prop :=
  ∀ st r4 r8 cs c, (∀ j < 4, Loose (stateLane st j)) → Tight (limbs r4) → Tight (limbs r8) →
    value (limbs r8) ≡ value (limbs r4) * value (limbs r4) [MOD poly1305.p] →
    inst.call_once kernel (st, r4, r8, cs, c) ⦃ out => ∀ j < 4, Loose (stateLane out j) ∧
      value (stateLane out j) ≡
        absorbAll (value (limbs r4)) (fun j => value (stateLane st j)) (quads cs.val c) j [MOD poly1305.p] ⦄

theorem flat_length {n : Usize} (l : List (Std.Array U8 n)) : (l.flatMap (·.val)).length = n.val * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.flatMap_cons, List.length_append, ih, a.property, List.length_cons]; ring

theorem bvs_append (a b : List U8) : bvs (a ++ b) = bvs a ++ bvs b := List.map_append

/-- The kernel's blocks are the bytes of its chunks, 64 at a time. -/
theorem quads_flatten (cs : List (Std.Array U8 128#usize)) (es : List (Std.Array U8 64#usize)) (he : es.length ≤ 1) :
    (∀ x ∈ quads cs es.head?, x.length = 64) ∧
      (quads cs es.head?).flatten = bvs (cs.flatMap (·.val)) ++ bvs (es.flatMap (·.val)) := by
  have hc : (∀ x ∈ cs.flatMap (fun c => [(bvs c.val).take 64, (bvs c.val).drop 64]), x.length = 64) ∧
      (cs.flatMap (fun c => [(bvs c.val).take 64, (bvs c.val).drop 64])).flatten = bvs (cs.flatMap (·.val)) := by
    induction cs with
    | nil => simp [bvs]
    | cons c cs ih =>
      have hl : (bvs c.val).length = 128 := by rw [length_bvs]; exact c.property
      refine ⟨?_, ?_⟩
      · intro x hx
        rw [List.flatMap_cons, List.mem_append] at hx
        rcases hx with hx | hx
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · rw [List.length_take, hl]; rfl
          · rw [List.length_drop, hl]
        · exact ih.1 x hx
      · rw [List.flatMap_cons, List.flatten_append, ih.2, List.flatMap_cons, bvs_append]
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.take_append_drop]
  have hd : (∀ x ∈ es.head?.toList.map fun c => bvs c.val, x.length = 64) ∧
      (es.head?.toList.map fun c => bvs c.val).flatten = bvs (es.flatMap (·.val)) := by
    match es, he with
    | [], _ => simp [bvs]
    | [e], _ =>
      have hl : (bvs e.val).length = 64 := by rw [length_bvs]; exact e.property
      simp [hl]
  refine ⟨fun x hx => ?_, by rw [quads, List.flatten_append, hc.2, hd.2]⟩
  rcases List.mem_append.1 hx with h | h
  · exact hc.1 x h
  · exact hd.1 x h

/-- The trailing scalar loop is `Poly1305::add_bytes`'s. -/
theorem loop1_eq (it : core.slice.iter.Iter (Std.Array U8 16#usize)) (p : Poly1305) :
    State.add_bytes_simd_loop1 it p = Poly1305.add_bytes_loop it p := rfl

theorem split64_spec (s : Slice U8) (h : 64 ≤ s.length) :
    ∃ (a : Std.Array U8 64#usize) (t : Slice U8), core.slice.Slice.split_first_chunk 64#usize s = ok (some (a, t)) ∧
      a.val = s.val.take 64 ∧ t.val = s.val.drop 64 := by
  unfold core.slice.Slice.split_first_chunk
  rw [dite_eq_left (show (64#usize : Usize).val ≤ s.length from h)]
  exact ⟨_, _, rfl, by rw [Std.Array.from_val]; rfl, by rw [Slice.from_val]; rfl⟩

/-- `flush` as `add_bytes_simd` spells it. -/
theorem flush_bind {α : Type _} {p : Poly1305} {b : Buffer} {k : Poly1305 → Result α} {Q : α → Prop}
    (h : Aeneas.Std.bind (flush p b) k ⦃ r => Q r ⦄) :
    (do
      let (o, b1) ← chacha20.low.generic.blockwise.Blockwise.take b
      let q ←
        match o with
        | none => ok { p with bw := b1 }
        | some block => Poly1305.process_whole_block { p with bw := b1 } block
      k q) ⦃ r => Q r ⦄ := by
  unfold flush chacha20.low.generic.blockwise.Blockwise.take at h
  unfold chacha20.low.generic.blockwise.Blockwise.take
  split <;> rename_i hc <;> simp only [hc, ↓reduceIte, bind_ok, uncurry_apply_pair] at h ⊢ <;> exact h

/-- The lanes' fold is RFC 8439's accumulator over everything they took. -/
theorem lanes_acc {r R a h : Nat} {head x : List (BitVec 8)} {xs : List (List (BitVec 8))} {l m : Nat → Nat}
    (hl : head.length % 16 = 0) (hx : x.length = 64) (hxs : ∀ x ∈ xs, x.length = 64)
    (hR : R ≡ r ^ 4 [MOD poly1305.p]) (ha : a % poly1305.p = padBlocks r 0 head)
    (v0 : l 0 ≡ a + quadBlock x 0 [MOD poly1305.p]) (vj : ∀ j < 4, j ≠ 0 → l j ≡ quadBlock x j [MOD poly1305.p])
    (hm : ∀ j < 4, m j ≡ absorbAll R l xs j [MOD poly1305.p]) (hh : h ≡ horner r m [MOD poly1305.p]) :
    h % poly1305.p = padBlocks r 0 (head ++ x ++ xs.flatten) := by
  have e0 : a ≡ padBlocks r 0 head [MOD poly1305.p] := by
    rw [Nat.ModEq, ha, Nat.mod_eq_of_lt (padBlocks_lt' _ _)]
  have e := rind.spec.poly1305.horner_absorbAll r R hR xs hxs _ l
    (rind.spec.poly1305.horner_init r _ l x hx (v0.trans (e0.add_right _)) vj)
  rw [← rind.spec.poly1305.padBlocks_append r (head.length / 16) 0 head x (by omega),
    ← rind.spec.poly1305.padBlocks_append r (head.length / 16 + 4) 0 (head ++ x) xs.flatten
      (by rw [List.length_append]; omega)] at e
  have t : h % poly1305.p = padBlocks r 0 (head ++ x ++ xs.flatten) % poly1305.p :=
    hh.trans ((rind.spec.poly1305.horner_congr hm).trans e)
  rw [t, Nat.mod_eq_of_lt (padBlocks_lt' _ _)]

/-- A call of at least 1024 bytes, whatever the buffer held before it. -/
theorem add_bytes_simd_spec {F : Type _} (inst) (kernel : F) (hk : Kernel inst kernel) (s : State)
    (key msg : List (BitVec 8)) (bytes : Slice U8) (hlen : 1024 ≤ bytes.length) (hs : Holds key msg s) :
    State.add_bytes_simd inst s bytes kernel ⦃ out => Holds key (msg ++ bvs bytes.val) out ⦄ := by
  obtain ⟨⟨hr, hrk, hsk, pre, hl, hacc, hu, rfl⟩, hp⟩ := hs
  unfold State.add_bytes_simd
  apply WP.spec_bind (leading_spec _ _ hu)
  rintro ⟨rest, b⟩ ⟨hb, hz, hinput⟩
  have hrest : 64 ≤ rest.length := by
    have e := congrArg List.length hinput
    have hbl : b.buffer.val.length = 16 := b.buffer.property
    simp only [List.length_append, pending, List.length_take, hbl] at e
    change 64 ≤ rest.val.length
    change 1024 ≤ bytes.val.length at hlen
    omega
  simp only [uncurry_apply_pair]
  apply flush_bind
  apply WP.spec_bind (flush_spec s.scalar b pre rest.length hl hr hacc hb hz)
  rintro q ⟨head, h16, hq, hqr, hqs, hqu, hz', hm⟩
  have hu0 : q.bw.used.val = 0 := by omega
  have hmsg : pre ++ bvs (pending s.scalar.bw) ++ bvs bytes.val = head ++ bvs rest.val := by
    rw [List.append_assoc, ← bvs_append, ← hinput, bvs_append, ← List.append_assoc, hm]
    simp [pending, hu0, bvs]
  obtain ⟨first4, rest', es, ef, er⟩ := split64_spec rest hrest
  simp only [es, bind_ok, core.option.Option.expect, Result.ofOption, uncurry_apply_pair]
  have hpow : (if s.has_powers then ok (q, s.r4, s.r8, s.has_powers) else do
      let (r4, r8) ← compute_powers q.r
      ok (q, r4, r8, true)) ⦃ x => x.1 = q ∧ Powers (wv s.scalar.r) x.2.1 x.2.2.1 ⦄ := by
    split
    · rename_i h
      exact (WP.spec_ok _).2 ⟨rfl, hrk ▸ hp h⟩
    · apply WP.spec_bind (compute_powers_spec q.r)
      rintro ⟨r4, r8⟩ h
      rw [hqr] at h
      exact (WP.spec_ok _).2 ⟨rfl, h⟩
  apply WP.spec_bind hpow
  rintro ⟨q', r4, r8, hb2⟩ ⟨rfl, t4, t8, p4, p8⟩
  simp only [uncurry_apply_pair] at t4 t8 p4 p8 ⊢
  apply WP.spec_bind (init_4lanes_spec q'.h first4 hq.1)
  rintro st ⟨hL, v0, vj⟩
  apply WP.spec_bind (as_chunks_spec 128#usize (by decide) rest')
  rintro ⟨cs, rem⟩ ⟨ec, lc⟩
  simp only [uncurry_apply_pair] at ec lc ⊢
  apply WP.spec_bind (as_chunks_spec 64#usize (by decide) rem)
  rintro ⟨ds, tail⟩ ⟨ed, ld⟩
  simp only [uncurry_apply_pair, core.slice.Slice.first, bind_ok] at ed ld ⊢
  have hds : ds.val.length ≤ 1 := by
    have e := congrArg List.length ed
    rw [List.length_append, flat_length] at e
    have : rem.val.length < 128 := by
      change rem.val.length = rest'.val.length % 128 at lc
      omega
    change 64 * ds.val.length + tail.val.length = rem.val.length at e
    omega
  obtain ⟨hq64, hqf⟩ := quads_flatten cs.val ds.val hds
  apply WP.spec_bind (hk st r4 r8 cs ds.val.head? hL t4 t8 p8)
  intro out ho
  apply WP.spec_bind (fold_loop_spec q'.r out (hqr ▸ hr) (fun j hj => (ho j hj).1) _
    (by simp [hv, Std.Array.repeat_val]))
  rintro h1 ⟨hb1, hv1⟩
  have hf64 : (bvs first4.val).length = 64 := by rw [length_bvs]; exact first4.property
  have hacc1 := lanes_acc h16 hf64 hq64 p4 hq.2 v0 vj (fun j hj => (ho j hj).2) (hqr ▸ hv1)
  rw [hqf] at hacc1
  have hpre : (head ++ bvs first4.val ++ (bvs (cs.val.flatMap (·.val)) ++ bvs (ds.val.flatMap (·.val)))).length % 16
      = 0 := by
    have c : (128#usize : Usize).val = 128 := rfl
    have d : (64#usize : Usize).val = 64 := rfl
    simp only [List.length_append, hf64, length_bvs, flat_length, c, d]
    omega
  generalize hP : head ++ bvs first4.val ++ (bvs (cs.val.flatMap (·.val)) ++ bvs (ds.val.flatMap (·.val))) = P at *
  have hmsg' : head ++ bvs rest.val = P ++ bvs tail.val := by
    rw [← hP, show rest.val = first4.val ++ rest'.val by rw [ef, er, List.take_append_drop], ← ec, ← ed]
    simp only [bvs_append, List.append_assoc]
  apply WP.spec_bind (as_chunks_spec 16#usize (by decide) tail)
  rintro ⟨blocks, last⟩ ⟨eb, lb⟩
  simp only [uncurry_apply_pair, SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    bind_ok, loop1_eq] at eb lb ⊢
  apply WP.spec_bind (loop_spec blocks P { q' with h := h1 } ⟨blocks, 0⟩ rfl (Nat.zero_le _) hpre (hqr ▸ hr)
    (by rw [hqr]; simpa [bvs] using (show Acc (wv s.scalar.r) h1 P from ⟨hb1, hacc1⟩)))
  rintro u ⟨hur, hus, hub, huh⟩
  simp only at hur hus hub huh
  apply WP.spec_bind (trailing_spec u.bw last (by rw [hub]; exact hqu) (by
    change last.length = tail.length % 16 at lb
    omega) (Or.inl (by rw [hub]; exact hu0)))
  rintro bw ⟨hbw, hbwv⟩
  apply (WP.spec_ok _).2
  have eur : u.r = s.scalar.r := hur.trans hqr
  have hpend : pending u.bw = [] := by rw [hub]; simp [pending, hu0]
  refine ⟨⟨?_, ?_, ?_, P ++ bvs (blocks.val.flatMap (·.val)), ?_, ?_, hbw, ?_⟩, fun _ => ?_⟩
  · simp only [eur]; exact hr
  · simp only [eur]; exact hrk
  · exact (congrArg wv (hus.trans hqs)).trans hsk
  · have d : (16#usize : Usize).val = 16 := rfl
    rw [List.length_append, length_bvs, flat_length, d]; omega
  · simp only [hur]; exact huh
  · simp only
    rw [hmsg, hmsg', ← eb, hbwv, hpend, List.nil_append, bvs_append, List.append_assoc]
  · rw [← hrk]; exact ⟨t4, t8, p4, p8⟩

/-- `State::add_bytes` at any length. -/
theorem state_add_bytes_spec {F : Type _} (inst) (kernel : F) (hk : Kernel inst kernel) (s : State)
    (key msg : List (BitVec 8)) (bytes : Slice U8) (hs : Holds key msg s) :
    State.add_bytes inst s bytes kernel ⦃ out => Holds key (msg ++ bvs bytes.val) out ⦄ := by
  unfold State.add_bytes
  simp only
  split
  · apply WP.spec_bind (update_spec s.scalar key msg bytes hs.1)
    intro p hp
    exact (WP.spec_ok _).2 ⟨hp, hs.2⟩
  · rename_i h
    refine add_bytes_simd_spec inst kernel hk s key msg bytes ?_ hs
    have hm : MIN_SIMD_BYTES.val = 1024 := by simp [MIN_SIMD_BYTES]
    have : ¬ (Slice.len bytes).val < MIN_SIMD_BYTES.val := h
    rw [hm, Slice.len_val] at this
    omega

/-! ## Any length -/

theorem finish_any_spec (p : Poly1305) (key msg : List (BitVec 8)) (hs : Streaming key msg p) :
    p.finish ⦃ t => bvs t.val = poly1305.mac key msg ⦄ := by
  by_cases hu0 : p.bw.used.val = 0
  · refine finish_spec p key msg hs ?_
    obtain ⟨-, -, -, pre, hpl, -, -, rfl⟩ := hs
    simpa [pending, hu0, bvs] using hpl
  obtain ⟨hr, hrk, hsk, pre, hpl, ⟨hlt, hmod⟩, hu, rfl⟩ := hs
  have hbl : p.bw.buffer.val.length = 16 := p.bw.buffer.property
  rw [finish_pending p (show (0#usize : Usize).val < p.bw.used.val from Nat.pos_of_ne_zero hu0)]
  step as ⟨t, ht, htl⟩
  have et : t.val = pending p.bw := by rw [ht, pending, Array.val_to_slice]; simp [List.slice]
  have hl : (pending p.bw).length = p.bw.used.val := by simp [pending, hbl]; omega
  have hl' : t.length = p.bw.used.val := by rw [← hl, ← et]
  step with process_last_block_spec p t (by omega) hr hlt as ⟨q, es, hq, em⟩
  apply WP.spec_mono (finish_empty_spec { q with bw := { p.bw with used := 0#usize } } hq rfl)
  intro o ho
  rw [ho, rind.spec.poly1305.mac_tail key pre (bvs (pending p.bw)) hpl (by rw [length_bvs]; omega)
    (List.ne_nil_of_length_pos (by rw [length_bvs]; omega))]
  simp only
  have m (a b c r : Nat) : (a + b + c) * r % poly1305.p = (a % poly1305.p + b + c) * r % poly1305.p :=
    ((((Nat.mod_modEq a _).symm).add_right b).add_right c).mul_right r
  rw [es, em, hsk, length_bvs, et, hl', hl, ← hrk, ← hmod, m]

/-! ## The dispatch -/

/-- `low::x86_64::poly1305::Unbounded`, whichever path the CPU picked. -/
def Taken (key msg : List (BitVec 8)) : low.x86_64.poly1305.Unbounded → Prop
  | .Scalar p => Streaming key msg p
  | .Avx2 p => Holds key msg p.state

/-- `run_avx2` meets what `State::add_bytes` asks. -/
theorem avx2_kernel : Kernel
    low.x86_64.poly1305.Avx2Poly1305.add_bytes.closure.Insts.CoreOpsFunctionFnOnceTupleArrayArrayU3245Shared2ArrayU325Shared3ArrayU325Shared4SliceArrayU8128OptionShared5ArrayU864ArrayArrayU3245
    () :=
  fun st r4 r8 cs c hs h4 h8 hR => rind.x86_64.poly1305x4.run_spec st r4 r8 cs c hs h4 h8 hR

theorem unbounded_new_spec (key : Std.Array U8 32#usize) (hc : ∃ t, low.x86_64.cpu.HaveAvx2.check = ok t) :
    low.x86_64.poly1305.Unbounded.new key ⦃ u => Taken (bvs key.val) [] u ⦄ := by
  obtain ⟨t, ht⟩ := hc
  unfold low.x86_64.poly1305.Unbounded.new
  rw [ht, bind_ok]
  cases t with
  | none =>
    apply WP.spec_bind (new_spec key)
    intro p hp
    exact (WP.spec_ok _).2 hp
  | some t =>
    simp only [low.x86_64.poly1305.Avx2Poly1305.new, State.new]
    simp only [Aeneas.Std.bind_assoc]
    apply WP.spec_bind (new_spec key)
    intro p hp
    simp only [bind_ok, WP.spec_ok]
    exact ⟨hp, fun h => absurd h (by simp)⟩

theorem unbounded_add_bytes_spec (u : low.x86_64.poly1305.Unbounded) (key msg : List (BitVec 8)) (bytes : Slice U8)
    (hu : Taken key msg u) :
    u.add_bytes bytes ⦃ out => Taken key (msg ++ bvs bytes.val) out ⦄ := by
  unfold low.x86_64.poly1305.Unbounded.add_bytes
  cases u with
  | Scalar p =>
    apply WP.spec_bind (update_spec p key msg bytes hu)
    intro p hp
    exact (WP.spec_ok _).2 hp
  | Avx2 p =>
    simp only [low.x86_64.poly1305.Avx2Poly1305.add_bytes]
    simp only [Aeneas.Std.bind_assoc]
    apply WP.spec_bind (state_add_bytes_spec _ _ avx2_kernel p.state key msg bytes hu)
    intro p hp
    simp only [bind_ok, WP.spec_ok]
    exact hp

theorem unbounded_finish_spec (u : low.x86_64.poly1305.Unbounded) (key msg : List (BitVec 8)) (hu : Taken key msg u) :
    u.finish ⦃ t => bvs t.val = poly1305.mac key msg ⦄ := by
  unfold low.x86_64.poly1305.Unbounded.finish
  cases u with
  | Scalar p => exact finish_any_spec p key msg hu
  | Avx2 p => exact finish_any_spec p.state.scalar key msg hu.1

/-- `new`, one `add_bytes` for each of `chunks`, then `finish`, as callers
run it. -/
def tag (key : Std.Array U8 32#usize) (chunks : List (Slice U8)) : Result (Std.Array U8 16#usize) := do
  let u ← low.x86_64.poly1305.Unbounded.new key
  let u ← chunks.foldlM low.x86_64.poly1305.Unbounded.add_bytes u
  u.finish

/-- RFC 8439's tag of a message however it is split across `add_bytes`
calls, on either path and whichever calls reach the AVX2 kernel. -/
theorem unbounded_spec (key : Std.Array U8 32#usize) (chunks : List (Slice U8))
    (hc : ∃ t, low.x86_64.cpu.HaveAvx2.check = ok t) :
    tag key chunks ⦃ t => bvs t.val = poly1305.mac (bvs key.val) (chunks.flatMap fun c => bvs c.val) ⦄ := by
  have go (chunks : List (Slice U8)) : ∀ u msg, Taken (bvs key.val) msg u →
      chunks.foldlM low.x86_64.poly1305.Unbounded.add_bytes u ⦃ out =>
        Taken (bvs key.val) (msg ++ chunks.flatMap fun c => bvs c.val) out ⦄ := by
    induction chunks with
    | nil => intro u msg hu; exact (WP.spec_ok _).2 (by simpa using hu)
    | cons c cs ih =>
      intro u msg hu
      rw [List.foldlM_cons]
      apply WP.spec_bind (unbounded_add_bytes_spec u _ _ c hu)
      intro v hv
      rw [List.flatMap_cons, ← List.append_assoc]
      exact ih v _ hv
  unfold tag
  apply WP.spec_bind (unbounded_new_spec key hc)
  intro u hu
  apply WP.spec_bind (go chunks u [] hu)
  intro v hv
  exact unbounded_finish_spec v _ _ hv

end rind.x86_64.poly_unbounded
