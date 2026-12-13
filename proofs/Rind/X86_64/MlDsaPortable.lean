module
public import Rind.X86_64.MlDsa.Funs
public import Rind.X86_64.MlKemCoding
public import Rind.MlDsaRounding
public import Rind.Spec
@[expose] public section

/-!
# Portable ML-DSA routines

The routines of `low::generic::mldsa_poly`, rind's port of mldsa-native's
portable C, which x86_64 runs on a CPU without AVX2, proven over Aeneas's
translation. Each states what the AVX2 wrapper specs in
`Rind.X86_64.MlDsaRoutines` state, in natural coefficient order.
-/

open Aeneas Aeneas.Std Result

namespace rind.x86_64.MlDsaPortable

open low.generic.mldsa_poly

/-- The array the routines take. -/
abbrev Coeffs := Std.Array I32 256#usize

/-! ## Arithmetic -/

/-- A value of `i32`'s range, reduced as `i32` arithmetic wraps. -/
theorem bmod32 (v : ℤ) (h1 : -2147483648 ≤ v) (h2 : v < 2147483648) : v.bmod (2 ^ 32) = v :=
  Int.bmod_eq_of_le (by norm_num; omega) (by norm_num; omega)

/-- A value of `i64`'s range, reduced as `i64` arithmetic wraps. -/
theorem bmod64 (v : ℤ) (h1 : -9223372036854775808 ≤ v) (h2 : v < 9223372036854775808) :
    v.bmod (2 ^ 64) = v :=
  Int.bmod_eq_of_le (by norm_num; omega) (by norm_num; omega)

theorem i32_bounds (a : I32) : -2147483648 ≤ a.val ∧ a.val < 2147483648 := by
  scalar_tac

theorem Q_val : low.generic.mldsa_poly.Q.val = 8380417 := by
  unfold low.generic.mldsa_poly.Q; rfl

/-- The value barrier on an `i32` is the identity. -/
theorem opaque_i32 (x : I32) : low.ct.opaque I32.Insts.RindLowCtOpaque x = ok x := by
  simp only [low.ct.opaque, I32.Insts.RindLowCtOpaque.opaque, low.ct.opaque_u32, lift, bind_ok]
  congr 1
  rw [IScalar.eq_equiv_bv_eq, UScalar.hcast_bv_eq, IScalar.hcast_bv_eq]
  ext i hi
  simp only [BitVec.getElem_setWidth, BitVec.getLsbD_signExtend]
  simp [show i < 32 by simpa using hi, BitVec.getLsbD_eq_getElem]

/-- `negative_mask` is all ones for a negative value, else zero. -/
@[step] theorem negative_mask_spec (a : I32) :
    negative_mask a ⦃ m => m.val = if a.val < 0 then -1 else 0 ⦄ := by
  have ha := i32_bounds a
  unfold negative_mask
  step as ⟨s, hs, _⟩
  rw [opaque_i32, WP.spec_ok, hs, Int.shiftRight_eq_div_pow]
  split_ifs with h
  · change a.val / 2 ^ 31 = -1; omega
  · change a.val / 2 ^ 31 = 0; omega

/-- A mask of all ones or zeros, and a value. -/
theorem and_mask (m x : I32) (c : Prop) [Decidable c] (h : m.val = if c then -1 else 0) :
    (m &&& x).val = if c then x.val else 0 := by
  have hb : m.bv = if c then (-1 : BitVec 32) else 0 := by
    apply BitVec.eq_of_toInt_eq
    rw [IScalar.bv_toInt_eq, h]
    split <;> rfl
  rw [← IScalar.bv_toInt_eq, IScalar.bv_and]
  simp only [hb]
  rw [← IScalar.bv_toInt_eq]
  split
  · rw [show (-1 : BitVec 32) = BitVec.allOnes 32 by decide, BitVec.allOnes_and]
  · simp

/-- A mask's bits: all ones or zeros. -/
theorem mask_bv (m : I32) (c : Prop) [Decidable c] (h : m.val = if c then -1 else 0) :
    m.bv = if c then BitVec.allOnes 32 else 0 := by
  apply BitVec.eq_of_toInt_eq
  rw [IScalar.bv_toInt_eq, h]
  split <;> rfl

/-- A value, xored with its sign mask: its one's complement where negative. -/
theorem xor_mask (x m : I32) (h : m.val = if x.val < 0 then -1 else 0) :
    (x ^^^ m).val = if x.val < 0 then -x.val - 1 else x.val := by
  have hb := mask_bv m _ h
  rw [← IScalar.bv_toInt_eq, IScalar.bv_xor]
  simp only [hb]
  split
  · have hxv : x.val = (x.bv.toNat : ℤ).bmod 4294967296 := by
      rw [← IScalar.bv_toInt_eq, BitVec.toInt_eq_toNat_bmod]; rfl
    rw [show x.bv ^^^ BitVec.allOnes 32 = ~~~x.bv by
      ext i hi; simp only [BitVec.getElem_xor, BitVec.getElem_not, BitVec.getElem_allOnes, Bool.xor_true],
      BitVec.toInt_not]
    have := x.bv.isLt
    simp only [show (2 : ℕ) ^ IScalarTy.I32.numBits = 4294967296 by simp [IScalarTy.numBits],
      show (2 : ℤ) ^ IScalarTy.I32.numBits = 4294967296 by simp [IScalarTy.numBits]] at *
    push_cast at *
    simp only [Int.bmod_def] at *
    split_ifs at * <;> omega
  · rw [show x.bv ^^^ 0 = x.bv by ext i; simp, IScalar.bv_toInt_eq]

/-- Two masks, ored. -/
theorem or_mask (t u : I32) (A B : Prop) [Decidable A] [Decidable B]
    (ht : t.val = if A then -1 else 0) (hu : u.val = if B then -1 else 0) :
    (t ||| u).val = if A ∨ B then -1 else 0 := by
  have hbt := mask_bv t _ ht
  have hbu := mask_bv u _ hu
  rw [← IScalar.bv_toInt_eq, IScalar.bv_or]
  simp only [hbt, hbu]
  by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB] <;> rfl

/-- A non-negative `i32` is its bits read unsigned, below `2 ^ 31`. -/
theorem nonneg_toNat (v : I32) (hv : 0 ≤ v.val) : v.val = v.bv.toNat ∧ v.bv.toNat < 2 ^ 31 := by
  have hvv : v.val = (v.bv.toNat : ℤ).bmod 4294967296 := by
    rw [← IScalar.bv_toInt_eq, BitVec.toInt_eq_toNat_bmod]; rfl
  have : v.bv.toNat < 4294967296 := v.bv.isLt
  simp only [Int.bmod_def] at hvv
  constructor <;> split_ifs at hvv <;> omega

/-- The low `k` bits of a non-negative `i32`. -/
theorem and_low (v c : I32) (k : ℕ) (hk : k < 31) (hv : 0 ≤ v.val) (hc : c.val = 2 ^ k - 1) :
    (v &&& c).val = v.val % 2 ^ k := by
  obtain ⟨hv1, hv2⟩ := nonneg_toNat v hv
  have hc0 : 0 ≤ c.val := by rw [hc]; have : (1 : ℤ) ≤ 2 ^ k := one_le_pow₀ (by norm_num); omega
  obtain ⟨hc1, hc2⟩ := nonneg_toNat c hc0
  have hck : c.bv.toNat = 2 ^ k - 1 := by
    have h2 : (2 : ℤ) ^ k = ((2 ^ k : ℕ) : ℤ) := by push_cast; rfl
    have : (1 : ℕ) ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  have hand : (v.bv &&& c.bv).toNat = v.bv.toNat % 2 ^ k := by
    rw [BitVec.toNat_and, hck, Nat.and_two_pow_sub_one_eq_mod]
  have hlt : v.bv.toNat % 2 ^ k < 2 ^ 31 :=
    lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [← IScalar.bv_toInt_eq, IScalar.bv_and, BitVec.toInt_eq_toNat_of_lt (by rw [hand]; simp [IScalarTy.numBits]; omega),
    hand, hv1]
  push_cast
  rfl

/-- A mask's complement. -/
theorem not_mask (m : I32) (c : Prop) [Decidable c] (h : m.val = if c then -1 else 0) :
    (~~~m).val = if c then 0 else -1 := by
  have hb := mask_bv m _ h
  rw [← IScalar.bv_toInt_eq, IScalar.bv_not]
  simp only [hb]
  split
  · rw [show ~~~BitVec.allOnes 32 = 0 by ext i hi; simp]; rfl
  · rw [show ~~~(0 : BitVec 32) = BitVec.allOnes 32 by ext i hi; simp]; rfl

/-- A value, and a mask. -/
theorem and_mask' (x m : I32) (c : Prop) [Decidable c] (h : m.val = if c then -1 else 0) :
    (x &&& m).val = if c then x.val else 0 := by
  rw [← and_mask m x c h, ← IScalar.bv_toInt_eq, ← IScalar.bv_toInt_eq, IScalar.bv_and, IScalar.bv_and,
    BitVec.and_comm]

/-- Montgomery reduction: `r * 2 ^ 32` is `a` modulo `q`, with `|r| < q`, for
`|a| < 2 ^ 31 q`. -/
theorem montgomery_reduce_spec (a : I64) (ha : |a.val| < 2 ^ 31 * 8380417) :
    montgomery_reduce a ⦃ r =>
      r.val * 2 ^ 32 ≡ a.val [ZMOD 8380417] ∧ |r.val| ≤ 8380416 ⦄ := by
  have ha' := abs_lt.mp ha
  unfold montgomery_reduce
  step as ⟨lo, hlo⟩
  have hl : (lo.val : ℤ) = a.val % 4294967296 := by
    rw [hlo, IScalar.hcast_val_eq]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  step as ⟨product, hproduct⟩
  have hp : (product.val : ℤ) = (a.val * 58728449) % 4294967296 := by
    rw [hproduct, core.num.U32.wrapping_mul_val_eq, montgomery_reduce.QINV,
      show UScalar.size UScalarTy.U32 = 4294967296 by simp [UScalar.size, U32.size, U32.numBits, UScalarTy.numBits],
      show (58728449#u32 : U32).val = 58728449 from rfl]
    push_cast
    rw [hl]
    omega
  step as ⟨t, ht⟩
  have htv : t.val = (a.val * 58728449).bmod 4294967296 := by
    rw [ht, UScalar.hcast_val_eq]
    change (product.val : ℤ).bmod 4294967296 = _
    rw [hp]
    exact Int.emod_bmod _ 4294967296
  have htb := i32_bounds t
  step as ⟨t64, ht64⟩
  have ht64v : t64.val = t.val := by simp [ht64]
  step as ⟨q64, hq64⟩
  have hq : q64.val = 8380417 := by simp [hq64, Q_val]
  step as ⟨multiple, hmultiple⟩
  have hm : multiple.val = t.val * 8380417 := by
    rw [hmultiple, core.num.I64.wrapping_mul_val_eq, ht64v, hq]
    exact bmod64 _ (by omega) (by omega)
  step as ⟨difference, hdifference⟩
  have hd : difference.val = a.val - t.val * 8380417 := by
    rw [hdifference, core.num.I64.wrapping_sub_val_eq, hm]
    exact bmod64 _ (by omega) (by omega)
  obtain ⟨k, hk⟩ := Int.dvd_bmod_sub_self (x := a.val * 58728449) (m := 4294967296)
  rw [← htv] at hk
  -- 58728449 * 8380417 = 1 + 114592 * 2 ^ 32, so the shift divides exactly.
  have hdiv : 4294967296 ∣ difference.val := ⟨-114592 * a.val - k * 8380417, by omega⟩
  step as ⟨quotient, hquotient, _⟩
  have hqr : quotient.val = difference.val / 4294967296 := by
    rw [hquotient, Int.shiftRight_eq_div_pow]
    rfl
  have hexact : 4294967296 * quotient.val = difference.val := by
    rw [hqr, Int.mul_ediv_cancel_of_dvd hdiv]
  have hbounds : -8380416 ≤ quotient.val ∧ quotient.val ≤ 8380416 := by omega
  simp only [WP.spec_ok, IScalar.cast_val_eq]
  rw [show (2 ^ min IScalarTy.I32.numBits IScalarTy.I64.numBits : ℕ) = 2 ^ 32 by decide,
    bmod32 _ (by omega) (by omega)]
  refine ⟨Int.modEq_iff_dvd.mpr ⟨t.val, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩⟩

/-- Field multiplication, scaled by `2 ^ -32`. -/
theorem fqmul_spec (a b : I32) (hab : |a.val * b.val| < 2 ^ 31 * 8380417) :
    fqmul a b ⦃ r =>
      r.val * 2 ^ 32 ≡ a.val * b.val [ZMOD 8380417] ∧ |r.val| ≤ 8380416 ⦄ := by
  have hab' := abs_lt.mp hab
  unfold fqmul
  step as ⟨a64, ha64⟩
  step as ⟨b64, hb64⟩
  step as ⟨p, hp⟩
  have hprod : p.val = a.val * b.val := by
    rw [hp, core.num.I64.wrapping_mul_val_eq]
    simp only [ha64, hb64, IScalar.cast_val_eq,
      IScalar.val_mod_pow_greater_numBits _ _ (by decide : IScalarTy.I32.numBits ≤ IScalarTy.I64.numBits)]
    exact bmod64 _ (by omega) (by omega)
  apply WP.spec_mono (montgomery_reduce_spec p (by rw [hprod]; exact hab))
  intro r hr
  rwa [hprod] at hr

/-! ## Coefficient loops -/

/-- Reading a list after a write. -/
theorem set_getElem! {α : Type} [Inhabited α] (l : List α) {i : Nat} (j : Nat) (x : α)
    (hi : i < l.length) : (l.set i x)[j]! = if i = j then x else l[j]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set]
  split <;> simp_all

/-- A loop over `0..256` that rewrites each coefficient of its array once,
from the coefficient alone, as `P` relates them. -/
theorem map_loop (P : ℕ → I32 → I32 → Prop)
    (body : core.ops.range.Range Usize × Coeffs →
      Result (ControlFlow (core.ops.range.Range Usize × Coeffs) Coeffs))
    (hbody : ∀ (it : core.ops.range.Range Usize) (g : Coeffs), it.end.val = 256 →
      it.start.val ≤ 256 →
      body (it, g) ⦃ r => match r with
        | .done y => it.start.val = 256 ∧ y = g
        | .cont x => it.start.val < 256 ∧ x.1.end.val = 256 ∧ x.1.start.val = it.start.val + 1 ∧
            ∃ v, P it.start.val (g.val[it.start.val]!) v ∧ x.2 = g.set it.start v ⦄)
    (a : Coeffs) :
    loop body ({ start := 0#usize, «end» := 256#usize }, a) ⦃ r =>
      ∀ i < 256, P i (a.val[i]!) (r.val[i]!) ⦄ := by
  apply MlKemCoding.range_loop' (σ := Coeffs) 256
    (fun t (g : Coeffs) => (∀ i < t, P i (a.val[i]!) (g.val[i]!)) ∧ ∀ i, t ≤ i → g.val[i]! = a.val[i]!)
    _ body _ { start := 0#usize, «end» := 256#usize } a (by simp) (by simp)
    ⟨fun i hi => by simp at hi, fun _ _ => rfl⟩
  rintro it g he hs ⟨hinv, hrest⟩
  apply WP.spec_mono (hbody it g he hs)
  rintro (x | y) h
  · obtain ⟨hlt, he1, hs1, v, hv, hx⟩ := h
    have hgl : g.val.length = 256 := g.property
    refine ⟨he1, hs1, hlt, fun k hk => ?_, fun k hk => ?_⟩
    · rw [hx, Std.Array.set_val_eq, set_getElem! _ _ _ (by omega)]
      by_cases hke : it.start.val = k
      · subst hke
        rw [ite_eq_left rfl, ← hrest _ le_rfl]
        exact hv
      · rw [ite_eq_right hke]
        exact hinv k (by omega)
    · rw [hx, Std.Array.set_val_eq, set_getElem! _ _ _ (by omega), ite_eq_right (by omega)]
      exact hrest k (by omega)
  · obtain ⟨h1, rfl⟩ := h
    intro i hi
    exact hinv i (by omega)

/-! ## `caddq` and `reduce` -/

/-- `caddq`: each coefficient's representative in `[0, q)`. -/
theorem mldsa_caddq_spec (a : Coeffs) (hb : ∀ i < 256, |(a.val[i]!).val| < 8380417) :
    mldsa_caddq a ⦃ r => ∀ i < 256, (r.val[i]!).val = (a.val[i]!).val % 8380417 ⦄ := by
  unfold mldsa_caddq mldsa_caddq_loop
  apply WP.spec_mono (map_loop (fun _ x y => |x.val| < 8380417 → y.val = x.val % 8380417) _ ?_ a)
  · intro r hr i hi
    exact hr i hi (hb i hi)
  intro it g he hs
  unfold mldsa_caddq_loop.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    have hj : it.start.val < 256 := by omega
    have hgl : g.val.length = 256 := g.property
    step as ⟨x, hx⟩
    have hxe : g.val[it.start.val]! = x := by
      rw [hx, getElem!_pos g.val _ (by omega)]
    step with negative_mask_spec as ⟨mm, hmm⟩
    step as ⟨m, hm⟩
    step as ⟨y, hy⟩
    step as ⟨g1, hg1⟩
    refine ⟨hj, by rw [he1]; exact he, hst, y, fun hxb => ?_, hg1⟩
    rw [hxe] at hxb ⊢
    have hxb' := abs_lt.mp hxb
    rw [hy, core.num.I32.wrapping_add_val_eq]
    rw [hm, and_mask mm _ _ hmm, Q_val]
    split_ifs with hneg
    · rw [bmod32 _ (by omega) (by omega)]
      omega
    · rw [add_zero, bmod32 _ (by omega) (by omega)]
      omega
  · obtain ⟨rfl, -⟩ := ho
    simp only [WP.spec_ok, and_true]
    omega

/-- `reduce` keeps each coefficient modulo `q` and brings it within
`2 ^ 22 + 16382` in magnitude, for coefficients at most `2 ^ 24` in magnitude:
it subtracts `t q` for `t = ⌊(x + 2 ^ 22) / 2 ^ 23⌋`, at most 2 in magnitude. -/
theorem mldsa_reduce_spec (a : Coeffs) (ha : ∀ i < 256, |(a.val[i]!).val| ≤ 2 ^ 24) :
    mldsa_reduce a ⦃ r => ∀ i < 256,
      (r.val[i]!).val ≡ (a.val[i]!).val [ZMOD 8380417] ∧ |(r.val[i]!).val| ≤ 4210686 ⦄ := by
  unfold mldsa_reduce mldsa_reduce_loop
  have hl : (Slice.len (Array.to_slice a)) = 256#usize := by
    apply UScalar.eq_of_val_eq; simp
  simp only [lift, bind_ok, Std.bind_pure, hl]
  apply WP.spec_mono (map_loop (fun _ x y => |x.val| ≤ 2 ^ 24 →
    y.val ≡ x.val [ZMOD 8380417] ∧ |y.val| ≤ 4210686) _ ?_ a)
  · intro r hr i hi
    exact hr i hi (ha i hi)
  intro it g he hs
  unfold mldsa_reduce_loop.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    have hj : it.start.val < 256 := by omega
    have hgl : g.val.length = 256 := g.property
    step as ⟨x, hx⟩
    have hxe : g.val[it.start.val]! = x := by
      rw [hx, getElem!_pos g.val _ (by omega)]
    step*
    refine ⟨hj, by rw [he1]; exact he, hst, _, fun hxb => ?_, a1_post⟩
    rw [hxe] at hxb ⊢
    have hxb' := abs_le.mp hxb
    have hi1 : i1.val = 2 ^ 22 := by
      rw [i1_post]
      simp only [I32.size, I32.numBits, IScalarTy.numBits, Int.shiftLeft_eq]
      decide
    have hi2 : i2.val = x.val + 2 ^ 22 := by
      rw [i2_post, core.num.I32.wrapping_add_val_eq, hi1]
      exact bmod32 _ (by omega) (by omega)
    have ht : t.val = (x.val + 2 ^ 22) / 2 ^ 23 := by
      rw [t_post, hi2, Int.shiftRight_eq_div_pow]
      rfl
    have hi3 : i3.val = t.val * 8380417 := by
      rw [i3_post, core.num.I32.wrapping_mul_val_eq, Q_val]
      exact bmod32 _ (by omega) (by omega)
    have hi4 : i4.val = x.val - t.val * 8380417 := by
      rw [i4_post, core.num.I32.wrapping_sub_val_eq, hi3]
      exact bmod32 _ (by omega) (by omega)
    rw [hi4]
    exact ⟨Int.modEq_iff_dvd.mpr ⟨t.val, by ring⟩, abs_le.mpr ⟨by rw [ht]; omega, by rw [ht]; omega⟩⟩
  · obtain ⟨rfl, -⟩ := ho
    simp only [WP.spec_ok, and_true]
    omega

/-! ## The norm check -/

/-- `chknorm`: 1 if a coefficient's magnitude reaches the bound, else 0. -/
theorem mldsa_chknorm_spec (a : Coeffs) (bound : U64) (hbound : bound.val < 2 ^ 31)
    (hb : ∀ i < 256, |(a.val[i]!).val| < 2 ^ 31) :
    mldsa_chknorm a bound ⦃ r =>
      r.val = if ∃ i < 256, (bound.val : ℤ) ≤ |(a.val[i]!).val| then 1 else 0 ⦄ := by
  unfold mldsa_chknorm mldsa_chknorm_loop
  have hal : a.val.length = 256 := a.property
  step as ⟨b32, hb32⟩
  have hbv : b32.val = bound.val := by
    rw [hb32, UScalar.hcast_val_eq]
    exact bmod32 _ (by omega) (by push_cast; omega)
  apply WP.spec_bind (MlKemCoding.range_loop' (σ := Coeffs × I32) (τ := I32) 256
    (fun k s => s.1 = a ∧ s.2.val = if ∃ i < k, (bound.val : ℤ) ≤ |(a.val[i]!).val| then -1 else 0)
    (fun t => t.val = if ∃ i < 256, (bound.val : ℤ) ≤ |(a.val[i]!).val| then -1 else 0)
    (fun x => mldsa_chknorm_loop.body b32 x.1 x.2.1 x.2.2) ?_
    { start := 0#usize, «end» := 256#usize } (a, 0#i32) (by simp) (by simp) ⟨rfl, by simp⟩)
  · intro t ht
    step as ⟨u, hu, _⟩
    rw [and_mask t _ _ ht] at hu
    simp only [WP.spec_ok, IScalar.hcast_val_eq, hu]
    split <;> rfl
  rintro it ⟨g, t⟩ he hs ⟨hga, ht⟩
  simp only at hga ht ⊢
  unfold mldsa_chknorm_loop.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    have hj : it.start.val < 256 := by omega
    step as ⟨c, hc⟩
    have hce : a.val[it.start.val]! = c := by rw [hc, ← hga, getElem!_pos g.val _ (by rw [hga]; omega)]
    have hcb := abs_lt.mp (hb _ hj)
    rw [hce] at hcb
    step with negative_mask_spec as ⟨m, hm⟩
    step as ⟨i, hi, _⟩
    rw [xor_mask c m hm] at hi
    step as ⟨ab, hab⟩
    have habv : ab.val = |c.val| := by
      rw [hab, core.num.I32.wrapping_sub_val_eq]
      by_cases hneg : c.val < 0
      · rw [if_pos hneg] at hi hm
        rw [hi, hm, abs_of_neg hneg, bmod32 _ (by omega) (by omega)]
        ring
      · rw [if_neg hneg] at hi hm
        rw [hi, hm, abs_of_nonneg (by omega), bmod32 _ (by omega) (by omega)]
        ring
    step as ⟨i1, hi1⟩
    have hi1v : i1.val = bound.val - 1 := by
      rw [hi1, core.num.I32.wrapping_sub_val_eq, hbv, show (1#i32 : I32).val = 1 from rfl]
      exact bmod32 _ (by omega) (by omega)
    step as ⟨i2, hi2⟩
    have hi2v : i2.val = bound.val - 1 - |c.val| := by
      rw [hi2, core.num.I32.wrapping_sub_val_eq, hi1v, habv]
      have := abs_nonneg c.val
      have := abs_lt.mpr hcb
      exact bmod32 _ (by omega) (by omega)
    step with negative_mask_spec as ⟨i3, hi3⟩
    step as ⟨t1, ht1, _⟩
    rw [or_mask t i3 _ _ ht hi3] at ht1
    refine ⟨by rw [he1]; exact he, hst, hj, hga, ?_⟩
    rw [ht1, hi2v]
    congr 1
    apply propext
    constructor
    · rintro (⟨i, hi, h⟩ | h)
      · exact ⟨i, by omega, h⟩
      · exact ⟨it.start.val, by omega, by rw [hce]; omega⟩
    · rintro ⟨i, hi, h⟩
      by_cases hik : i < it.start.val
      · exact Or.inl ⟨i, hik, h⟩
      · have : i = it.start.val := by omega
        subst this
        rw [hce] at h
        exact Or.inr (by omega)
  · obtain ⟨rfl, -⟩ := ho
    simp only [WP.spec_ok]
    have : it.start.val = 256 := by omega
    rw [ht, this]

/-! ## Decomposition -/

open rind.spec.mldsa (holDecompose cmod)

/-- The rounding for `gamma2 = (q - 1) / 32` is s2n-bignum's `mldsa_decompose_32`. -/
theorem decompose32_arith (a : ℕ) (ha : a < 8380417) :
    let r1 : ℤ := ((((a : ℤ) + 127) / 128 * 1025 + 2 ^ 21) / 2 ^ 22) % 16
    let r0 : ℤ := (a : ℤ) - r1 * 523776
    let r0' : ℤ := if 4190208 - r0 < 0 then r0 - 8380417 else r0
    (r1, r0') = (((holDecompose 523776 a).1 : ℤ), (holDecompose 523776 a).2) := by
  intro r1 r0 r0'
  have hc : (((a : ℤ) + 127) / 128 * 1025 + 2 ^ 21) / 2 ^ 22 ≤ 16 := by omega
  have hr1 : r1 = if (((a : ℤ) + 127) / 128 * 1025 + 2 ^ 21) / 2 ^ 22 = 16 then 0
      else (((a : ℤ) + 127) / 128 * 1025 + 2 ^ 21) / 2 ^ 22 := by
    simp only [r1]; split <;> omega
  have hq : (a : ℤ) % 523776 * 2 ≤ 523776 →
      (((a : ℤ) + 127) / 128 * 1025 + 2 ^ 21) / 2 ^ 22 = (a : ℤ) / 523776 := by
    intro h; omega
  have hq' : ¬ (a : ℤ) % 523776 * 2 ≤ 523776 →
      (((a : ℤ) + 127) / 128 * 1025 + 2 ^ 21) / 2 ^ 22 = (a : ℤ) / 523776 + 1 := by
    intro h; omega
  simp only [holDecompose, cmod, r0', r0]
  split_ifs <;> simp_all <;> omega

/-- The rounding for `gamma2 = (q - 1) / 88` is s2n-bignum's `mldsa_decompose_88`. -/
theorem decompose88_arith (a : ℕ) (ha : a < 8380417) :
    let c : ℤ := (((a : ℤ) + 127) / 128 * 11275 + 2 ^ 23) / 2 ^ 24
    let r1 : ℤ := if 43 - c < 0 then 0 else c
    let r0 : ℤ := (a : ℤ) - r1 * 190464
    let r0' : ℤ := if 4190208 - r0 < 0 then r0 - 8380417 else r0
    (r1, r0') = (((holDecompose 190464 a).1 : ℤ), (holDecompose 190464 a).2) := by
  intro c r1 r0 r0'
  have hc : c ≤ 44 := by omega
  have hq : (a : ℤ) % 190464 * 2 ≤ 190464 → c = (a : ℤ) / 190464 := by
    intro h; omega
  have hq' : ¬ (a : ℤ) % 190464 * 2 ≤ 190464 → c = (a : ℤ) / 190464 + 1 := by
    intro h; omega
  simp only [holDecompose, cmod, r0', r0, r1]
  split_ifs <;> simp_all <;> omega

/-- What the loop's tail needs of the rounding: the high part is small, and
the low part is the remainder, less `q` above `(q - 1) / 2`. -/
theorem hol_facts (m a : ℕ) (hm : m = 523776 ∨ m = 190464) (ha : a < 8380417) :
    0 ≤ ((holDecompose m a).1 : ℤ) ∧ ((holDecompose m a).1 : ℤ) ≤ 44 ∧
      (holDecompose m a).2 = (if 4190208 - ((a : ℤ) - (holDecompose m a).1 * m) < 0 then
        ((a : ℤ) - (holDecompose m a).1 * m) - 8380417 else (a : ℤ) - (holDecompose m a).1 * m) := by
  rcases hm with rfl | rfl
  · have h := decompose32_arith a ha
    simp only [Prod.ext_iff] at h
    obtain ⟨h1, h2⟩ := h
    refine ⟨by omega, by omega, ?_⟩
    rw [← h2, ← h1]
    push_cast
    rfl
  · have h := decompose88_arith a ha
    simp only [Prod.ext_iff] at h
    obtain ⟨h1, h2⟩ := h
    refine ⟨by omega, by split_ifs at h1 <;> omega, ?_⟩
    rw [← h2, ← h1]
    push_cast
    rfl

theorem GAMMA2_32_spec : GAMMA2_32 ⦃ g => g.val = 261888 ⦄ := by
  unfold GAMMA2_32 low.generic.mldsa_poly.Q
  step*

/-- `2 ^ k`, as an `i32` left shift of one computes it. -/
theorem one_shl (k : ℕ) (hk : k < 31) (r : I32) (h : r.val = (1 <<< k : ℤ).bmod I32.size) :
    r.val = 2 ^ k := by
  rw [h, Nat.shiftLeft_eq, one_mul, show I32.size = 2 ^ 32 by simp [I32.size, I32.numBits, IScalarTy.numBits]]
  push_cast
  have : (2 : ℤ) ^ k < 2 ^ 31 := pow_lt_pow_right₀ (by norm_num) hk
  have : (0 : ℤ) < 2 ^ k := by positivity
  exact bmod32 _ (by omega) (by omega)

theorem decompose_loop_spec (G : I32) (hG : G.val = 261888 ∨ G.val = 95232) (a1 a0 : Coeffs)
    (ha : ∀ i < 256, 0 ≤ (a0.val[i]!).val ∧ (a0.val[i]!).val < 8380417) :
    decompose G a1 a0 ⦃ out => ∀ i < 256,
      ((out.1.val[i]!).val, (out.2.val[i]!).val) =
        (((holDecompose (2 * G.val.toNat) (a0.val[i]!).val.toNat).1 : ℤ),
          (holDecompose (2 * G.val.toNat) (a0.val[i]!).val.toNat).2) ⦄ := by
  unfold decompose decompose_loop
  apply MlKemCoding.range_loop' (σ := Coeffs × Coeffs) 256
    (fun t s => (∀ i < t, ((s.1.val[i]!).val, (s.2.val[i]!).val) =
        (((holDecompose (2 * G.val.toNat) (a0.val[i]!).val.toNat).1 : ℤ),
          (holDecompose (2 * G.val.toNat) (a0.val[i]!).val.toNat).2)) ∧
      ∀ i, t ≤ i → s.2.val[i]! = a0.val[i]!)
    _ (fun x => decompose_loop.body G x.1 x.2.1 x.2.2) _
    { start := 0#usize, «end» := 256#usize } (a1, a0) (by simp) (by simp)
    ⟨fun i hi => by simp at hi, fun _ _ => rfl⟩
  rintro it ⟨g1, g0⟩ he hs ⟨hinv, hrest⟩
  simp only at hinv hrest ⊢
  unfold decompose_loop.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    have hj : it.start.val < 256 := by omega
    have hg0 : g0.val.length = 256 := g0.property
    have hg1 : g1.val.length = 256 := g1.property
    step as ⟨x, hx⟩
    have hxe : a0.val[it.start.val]! = x := by
      rw [← hrest _ le_rfl, hx, getElem!_pos g0.val _ (by omega)]
    obtain ⟨hx0, hxq⟩ := ha _ hj
    rw [hxe] at hx0 hxq
    step as ⟨i, hi⟩
    have hiv : i.val = x.val + 127 := by
      rw [hi, core.num.I32.wrapping_add_val_eq, show (127#i32 : I32).val = 127 from rfl]
      exact bmod32 _ (by omega) (by omega)
    step as ⟨r1, hr1, _⟩
    have hr1v : r1.val = (x.val + 127) / 128 := by
      rw [hr1, hiv, Int.shiftRight_eq_div_pow]; rfl
    step with GAMMA2_32_spec as ⟨g32, hg32⟩
    have hxn : (x.val.toNat : ℤ) = x.val := Int.toNat_of_nonneg hx0
    have hxq' : x.val.toNat < 8380417 := by omega
    -- The high part, by the parameter set's rounding.
    split
    · rename_i hGe
      have hG32 : G.val = 261888 := by rw [hGe, hg32]
      step as ⟨i2, hi2⟩
      have hi2v : i2.val = r1.val * 1025 := by
        rw [hi2, core.num.I32.wrapping_mul_val_eq, show (1025#i32 : I32).val = 1025 from rfl]
        exact bmod32 _ (by omega) (by omega)
      step as ⟨i3, hi3, _⟩
      have hi3v := one_shl 21 (by norm_num) i3 hi3
      step as ⟨i4, hi4⟩
      have hi4v : i4.val = r1.val * 1025 + 2 ^ 21 := by
        rw [hi4, core.num.I32.wrapping_add_val_eq, hi2v, hi3v]
        exact bmod32 _ (by omega) (by omega)
      step as ⟨r12, hr12, _⟩
      have hr12v : r12.val = (r1.val * 1025 + 2 ^ 21) / 2 ^ 22 := by
        rw [hr12, hi4v, Int.shiftRight_eq_div_pow]; rfl
      have hr11 : (r12 &&& 15#i32).val = ((holDecompose (2 * G.val.toNat) x.val.toNat).1 : ℤ) := by
        rw [and_low r12 _ 4 (by norm_num) (by rw [hr12v]; omega) rfl, hG32]
        have h := decompose32_arith x.val.toNat hxq'
        simp only [Prod.ext_iff] at h
        rw [show 2 * (261888 : ℤ).toNat = 523776 by rfl, ← h.1, hr12v, hr1v, hxn]
        norm_num
      generalize r12 &&& 15#i32 = r11 at hr11
      have hGn : (G.val.toNat : ℤ) = G.val := Int.toNat_of_nonneg (by omega)
      obtain ⟨hh0, hh44, hhlo⟩ := hol_facts (2 * G.val.toNat) x.val.toNat
        (by rcases hG with h | h <;> rw [h] <;> decide) hxq'
      push_cast at hhlo
      rw [hGn, hxn] at hhlo
      generalize hH : ((holDecompose (2 * G.val.toNat) x.val.toNat).1 : ℤ) = H at hr11 hh0 hh44 hhlo
      step as ⟨m2, hm2⟩
      step as ⟨i3, hi3⟩
      have hi3v : i3.val = H * (2 * G.val) := by
        rw [hi3, core.num.I32.wrapping_mul_val_eq, hr11, hm2]
        rcases hG with h | h <;> rw [h] <;> exact bmod32 _ (by omega) (by omega)
      step as ⟨r0, hr0⟩
      have hr0v : r0.val = x.val - H * (2 * G.val) := by
        rw [hr0, core.num.I32.wrapping_sub_val_eq, hi3v]
        rcases hG with h | h <;> rw [h] <;> exact bmod32 _ (by omega) (by omega)
      unfold low.generic.mldsa_poly.Q
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      have hi5v : i5.val = 4190208 := by rw [hi5, hi4]; rfl
      step as ⟨i6, hi6⟩
      have hi6v : i6.val = 4190208 - r0.val := by
        rw [hi6, core.num.I32.wrapping_sub_val_eq, hi5v, hr0v]
        rcases hG with h | h <;> rw [h] <;> exact bmod32 _ (by omega) (by omega)
      step with negative_mask_spec as ⟨i7, hi7⟩
      step as ⟨i8, hi8, _⟩
      rw [and_mask i7 _ _ hi7] at hi8
      step as ⟨r01, hr01⟩
      have hr01v : r01.val = (holDecompose (2 * G.val.toNat) x.val.toNat).2 := by
        rw [hr01, core.num.I32.wrapping_sub_val_eq, hi8, hhlo, hi6v, hr0v]
        rcases hG with h | h <;> rw [h] <;> split_ifs <;>
          first
            | (rw [sub_zero]; exact bmod32 _ (by omega) (by omega))
            | exact bmod32 _ (by omega) (by omega)
            | (rw [show (8380417#i32 : I32).val = 8380417 from rfl]; exact bmod32 _ (by omega) (by omega))
      step as ⟨g1', hg1'⟩
      step as ⟨g0', hg0'⟩
      refine ⟨by rw [he1]; exact he, hst, hj, fun k hk => ?_, fun k hk => ?_⟩
      · rw [hg1', hg0', Std.Array.set_val_eq, Std.Array.set_val_eq, set_getElem! _ _ _ (by omega),
          set_getElem! _ _ _ (by omega)]
        by_cases hke : it.start.val = k
        · subst hke
          rw [ite_eq_left rfl, ite_eq_left rfl, hxe, hr11, hr01v, hH]
          first | exact ⟨rfl, rfl⟩ | rfl
        · rw [ite_eq_right hke, ite_eq_right hke]
          first | exact hinv k (by omega) | exact Prod.ext_iff.mp (hinv k (by omega))
      · rw [hg0', Std.Array.set_val_eq, set_getElem! _ _ _ (by omega), ite_eq_right (by omega)]
        exact hrest k (by omega)
    · rename_i hGe
      have hG88 : G.val = 95232 := by
        rcases hG with h | h
        · exact absurd (IScalar.eq_of_val_eq (by rw [h, hg32])) hGe
        · exact h
      step as ⟨i2, hi2⟩
      have hi2v : i2.val = r1.val * 11275 := by
        rw [hi2, core.num.I32.wrapping_mul_val_eq, show (11275#i32 : I32).val = 11275 from rfl]
        exact bmod32 _ (by omega) (by omega)
      step as ⟨i3, hi3, _⟩
      have hi3v := one_shl 23 (by norm_num) i3 hi3
      step as ⟨i4, hi4⟩
      have hi4v : i4.val = r1.val * 11275 + 2 ^ 23 := by
        rw [hi4, core.num.I32.wrapping_add_val_eq, hi2v, hi3v]
        exact bmod32 _ (by omega) (by omega)
      step as ⟨r12, hr12, _⟩
      have hr12v : r12.val = (r1.val * 11275 + 2 ^ 23) / 2 ^ 24 := by
        rw [hr12, hi4v, Int.shiftRight_eq_div_pow]; rfl
      rw [opaque_i32, bind_ok]
      step as ⟨i6, hi6⟩
      have hi6v : i6.val = 43 - r12.val := by
        rw [hi6, core.num.I32.wrapping_sub_val_eq, show (43#i32 : I32).val = 43 from rfl]
        exact bmod32 _ (by omega) (by omega)
      step with negative_mask_spec as ⟨i7, hi7⟩
      step as ⟨i8, hi8⟩
      have hi8v : i8.val = if i6.val < 0 then 0 else -1 := by rw [hi8]; exact not_mask i7 _ hi7
      have hr11 : (r12 &&& i8).val = ((holDecompose (2 * G.val.toNat) x.val.toNat).1 : ℤ) := by
        rw [and_mask' r12 i8 (¬ i6.val < 0) (by rw [hi8v]; split_ifs <;> simp_all), hG88]
        have h := decompose88_arith x.val.toNat hxq'
        simp only [Prod.ext_iff] at h
        rw [show 2 * (95232 : ℤ).toNat = 190464 by rfl, ← h.1, hi6v, hr12v, hr1v, hxn]
        split_ifs <;> omega
      generalize r12 &&& i8 = r11 at hr11
      have hGn : (G.val.toNat : ℤ) = G.val := Int.toNat_of_nonneg (by omega)
      obtain ⟨hh0, hh44, hhlo⟩ := hol_facts (2 * G.val.toNat) x.val.toNat
        (by rcases hG with h | h <;> rw [h] <;> decide) hxq'
      push_cast at hhlo
      rw [hGn, hxn] at hhlo
      generalize hH : ((holDecompose (2 * G.val.toNat) x.val.toNat).1 : ℤ) = H at hr11 hh0 hh44 hhlo
      step as ⟨m2, hm2⟩
      step as ⟨i3, hi3⟩
      have hi3v : i3.val = H * (2 * G.val) := by
        rw [hi3, core.num.I32.wrapping_mul_val_eq, hr11, hm2]
        rcases hG with h | h <;> rw [h] <;> exact bmod32 _ (by omega) (by omega)
      step as ⟨r0, hr0⟩
      have hr0v : r0.val = x.val - H * (2 * G.val) := by
        rw [hr0, core.num.I32.wrapping_sub_val_eq, hi3v]
        rcases hG with h | h <;> rw [h] <;> exact bmod32 _ (by omega) (by omega)
      unfold low.generic.mldsa_poly.Q
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      have hi5v : i5.val = 4190208 := by rw [hi5, hi4]; rfl
      step as ⟨i6, hi6⟩
      have hi6v : i6.val = 4190208 - r0.val := by
        rw [hi6, core.num.I32.wrapping_sub_val_eq, hi5v, hr0v]
        rcases hG with h | h <;> rw [h] <;> exact bmod32 _ (by omega) (by omega)
      step with negative_mask_spec as ⟨i7, hi7⟩
      step as ⟨j8, hk8, _⟩
      rw [and_mask i7 _ _ hi7] at hk8
      step as ⟨r01, hr01⟩
      have hr01v : r01.val = (holDecompose (2 * G.val.toNat) x.val.toNat).2 := by
        rw [hr01, core.num.I32.wrapping_sub_val_eq, hk8, hhlo, hi6v, hr0v]
        rcases hG with h | h <;> rw [h] <;> split_ifs <;>
          first
            | (rw [sub_zero]; exact bmod32 _ (by omega) (by omega))
            | exact bmod32 _ (by omega) (by omega)
            | (rw [show (8380417#i32 : I32).val = 8380417 from rfl]; exact bmod32 _ (by omega) (by omega))
      step as ⟨g1', hg1'⟩
      step as ⟨g0', hg0'⟩
      refine ⟨by rw [he1]; exact he, hst, hj, fun k hk => ?_, fun k hk => ?_⟩
      · rw [hg1', hg0', Std.Array.set_val_eq, Std.Array.set_val_eq, set_getElem! _ _ _ (by omega),
          set_getElem! _ _ _ (by omega)]
        by_cases hke : it.start.val = k
        · subst hke
          rw [ite_eq_left rfl, ite_eq_left rfl, hxe, hr11, hr01v, hH]
          first | exact ⟨rfl, rfl⟩ | rfl
        · rw [ite_eq_right hke, ite_eq_right hke]
          first | exact hinv k (by omega) | exact Prod.ext_iff.mp (hinv k (by omega))
      · rw [hg0', Std.Array.set_val_eq, set_getElem! _ _ _ (by omega), ite_eq_right (by omega)]
        exact hrest k (by omega)
  · obtain ⟨rfl, -⟩ := ho
    simp only [WP.spec_ok]
    intro i hi
    exact Prod.ext_iff.mp (hinv i (by omega))

/-- Both outputs of the ML-DSA-65/87 decomposition, for canonical
coefficients, are s2n-bignum's `mldsa_decompose_32`'s parts. -/
theorem mldsa_decompose_32_spec (a1 a0 : Coeffs)
    (ha : ∀ i < 256, 0 ≤ (a0.val[i]!).val ∧ (a0.val[i]!).val < 8380417) :
    mldsa_decompose_32 a1 a0 ⦃ out => ∀ i < 256,
      ((out.1.val[i]!).val, (out.2.val[i]!).val) =
        (((holDecompose 523776 (a0.val[i]!).val.toNat).1 : ℤ), (holDecompose 523776 (a0.val[i]!).val.toNat).2) ⦄ := by
  unfold mldsa_decompose_32
  apply WP.spec_bind (decompose_loop_spec 261888#i32 (Or.inl rfl) a1 a0 ha)
  rintro ⟨o1, o2⟩ h
  exact (WP.spec_ok _).2 h

/-- Both outputs of the ML-DSA-44 decomposition are `mldsa_decompose_88`'s parts. -/
theorem mldsa_decompose_88_spec (a1 a0 : Coeffs)
    (ha : ∀ i < 256, 0 ≤ (a0.val[i]!).val ∧ (a0.val[i]!).val < 8380417) :
    mldsa_decompose_88 a1 a0 ⦃ out => ∀ i < 256,
      ((out.1.val[i]!).val, (out.2.val[i]!).val) =
        (((holDecompose 190464 (a0.val[i]!).val.toNat).1 : ℤ), (holDecompose 190464 (a0.val[i]!).val.toNat).2) ⦄ := by
  unfold mldsa_decompose_88
  apply WP.spec_bind (decompose_loop_spec 95232#i32 (Or.inr rfl) a1 a0 ha)
  rintro ⟨o1, o2⟩ h
  exact (WP.spec_ok _).2 h

/-! ## Hints -/

open rind.spec.mldsa (holUseHint32 holUseHint88)

/-- The hint's correction of one coefficient, whose parts are `hi` and `lo`. -/
def HintUsed (G : ℤ) (hbit r : ℕ) (y : I32) : Prop :=
  y.val = if G = 261888 then holUseHint32 hbit r else holUseHint88 hbit r

theorem use_hint_spec (G : I32) (hG : G.val = 261888 ∨ G.val = 95232) (a h : Coeffs)
    (ha : ∀ i < 256, 0 ≤ (a.val[i]!).val ∧ (a.val[i]!).val < 8380417)
    (hh : ∀ i < 256, (h.val[i]!).val = 0 ∨ (h.val[i]!).val = 1) :
    use_hint G a h ⦃ out => ∀ i < 256,
      HintUsed G.val (h.val[i]!).val.toNat (a.val[i]!).val.toNat (out.val[i]!) ⦄ := by
  unfold use_hint
  apply WP.spec_bind (decompose_loop_spec G hG _ a ha)
  rintro ⟨d1, d0⟩ hd
  unfold use_hint_loop
  apply WP.spec_mono (map_loop (fun j x y => x = d0.val[j]! → j < 256 →
    HintUsed G.val (h.val[j]!).val.toNat (a.val[j]!).val.toNat y) _ ?_ d0)
  · intro r hr i hi
    exact hr i hi rfl hi
  intro it g he hs
  unfold use_hint_loop.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    have hj : it.start.val < 256 := by omega
    have hgl : g.val.length = 256 := g.property
    have hd1l : d1.val.length = 256 := d1.property
    have hhl : h.val.length = 256 := h.property
    step as ⟨lo, hlo⟩
    step as ⟨hi, hhi⟩
    step as ⟨hb, hhb⟩
    have hloe : g.val[it.start.val]! = lo := by rw [hlo, getElem!_pos g.val _ (by omega)]
    have hhie : d1.val[it.start.val]! = hi := by rw [hhi, getElem!_pos d1.val _ (by omega)]
    have hhbe : h.val[it.start.val]! = hb := by rw [hhb, getElem!_pos h.val _ (by omega)]
    have hp := hd it.start.val hj
    simp only [Prod.ext_iff] at hp
    obtain ⟨hp1, hp2⟩ := hp
    rw [hhie] at hp1
    obtain ⟨hr0, hrq⟩ := ha _ hj
    have hrq' : (a.val[it.start.val]!).val.toNat < 8380417 := by omega
    have hm : 2 * G.val.toNat = 523776 ∨ 2 * G.val.toNat = 190464 := by
      rcases hG with h' | h' <;> rw [h'] <;> decide
    obtain ⟨hH0, hH44, -⟩ := hol_facts _ _ hm hrq'
    -- Name the parts.
    generalize hP : holDecompose (2 * G.val.toNat) (a.val[it.start.val]!).val.toNat = P at hp1 hp2 hH0 hH44
    obtain ⟨H, L⟩ := P
    simp only at hp1 hp2 hH0 hH44
    have hgoal : ∀ v : I32, (hb.val = 0 → v.val = H) →
        (hb.val = 1 → G.val = 261888 → lo.val = L → v.val = if L > 0 then ((H + 1) % 16 : ℕ) else ((H + 15) % 16 : ℕ)) →
        (hb.val = 1 → G.val = 95232 → lo.val = L → v.val = if L > 0 then (if H = 43 then 0 else H + 1 : ℕ)
          else (if H = 0 then 43 else H - 1 : ℕ)) →
        ∃ v', (g.val[it.start.val]! = d0.val[it.start.val]! → it.start.val < 256 →
          HintUsed G.val (h.val[it.start.val]!).val.toNat (a.val[it.start.val]!).val.toNat v') ∧
          Std.Array.set g it.start v = Std.Array.set g it.start v' := by
      intro v h0 h32 h88
      refine ⟨v, fun hx _ => ?_, rfl⟩
      rw [hloe] at hx
      unfold HintUsed
      rw [hhbe]
      rcases hh _ hj with hb' | hb' <;> rw [hhbe] at hb'
      · rw [hb', h0 hb']
        rcases hG with hG' | hG' <;> simp only [hG'] at hP ⊢ <;>
          simp [rind.spec.mldsa.holUseHint32, rind.spec.mldsa.holUseHint88, show (261888 : ℤ).toNat = 261888 by rfl,
            show (95232 : ℤ).toNat = 95232 by rfl] at hP ⊢ <;> rw [hP]
      · rw [hb']
        have hlo : lo.val = L := by rw [← hp2, ← hx]
        rcases hG with hG' | hG'
        · rw [h32 hb' hG' hlo]
          simp only [hG'] at hP ⊢
          simp [rind.spec.mldsa.holUseHint32, show (261888 : ℤ).toNat = 261888 by rfl] at hP ⊢
          rw [hP]
          split_ifs <;> first | rfl | omega
        · rw [h88 hb' hG' hlo]
          simp only [hG'] at hP ⊢
          simp [rind.spec.mldsa.holUseHint88, show (95232 : ℤ).toNat = 95232 by rfl] at hP ⊢
          rw [hP]
          split_ifs <;> first | rfl | omega
    have hH0' : (0 : ℤ) ≤ H := by exact_mod_cast Nat.zero_le H
    rcases hh _ hj with hb' | hb' <;> rw [hhbe] at hb'
    · have hb0 : hb = 0#i32 := IScalar.eq_of_val_eq (by rw [hb']; rfl)
      subst hb0
      simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, bind_ok]
      step as ⟨g1, hg1⟩
      obtain ⟨v', hv', hset⟩ := hgoal hi (fun _ => hp1) (fun h => by simp at h) (fun h => by simp at h)
      exact ⟨hj, by rw [he1]; exact he, hst, v', hv', hg1.trans hset⟩
    · have hb1 : (hb != 0#i32) = true := by
        simp only [bne_iff_ne, ne_eq]
        intro h0; rw [h0] at hb'; simp at hb'
      rw [if_pos hb1]
      step with GAMMA2_32_spec as ⟨g32, hg32⟩
      split
      · rename_i hGe
        have hG32 : G.val = 261888 := by rw [hGe, hg32]
        split
        · rename_i hpos
          step as ⟨i3, hi3⟩
          step as ⟨a13, ha13, _⟩
          step as ⟨g1, hg1⟩
          have hv : a13.val = (((H + 1) % 16 : ℕ) : ℤ) := by
            rw [ha13, and_low i3 _ 4 (by norm_num) (by rw [hi3, hp1]; omega) rfl, hi3, hp1]
            push_cast; omega
          obtain ⟨v', hv', hset⟩ := hgoal a13 (fun h => by omega) (fun _ _ hl => by
            rw [if_pos (by rw [← hl]; exact hpos), hv]) (fun _ h => by omega)
          exact ⟨hj, by rw [he1]; exact he, hst, v', hv', hg1.trans hset⟩
        · rename_i hpos
          step as ⟨i3, hi3⟩
          step as ⟨a13, ha13, _⟩
          step as ⟨g1, hg1⟩
          have hv : a13.val = (((H + 15) % 16 : ℕ) : ℤ) := by
            rw [ha13]
            by_cases hH : H = 0
            · subst hH
              rw [and_mask i3 _ True (by rw [hi3, hp1]; rfl)]
              rfl
            · rw [and_low i3 _ 4 (by norm_num) (by rw [hi3, hp1]; omega) rfl, hi3, hp1]
              push_cast; omega
          obtain ⟨v', hv', hset⟩ := hgoal a13 (fun h => by omega) (fun _ _ hl => by
            rw [if_neg (by rw [← hl]; exact hpos), hv]) (fun _ h => by omega)
          exact ⟨hj, by rw [he1]; exact he, hst, v', hv', hg1.trans hset⟩
      · rename_i hGe
        have hG88 : G.val = 95232 := by
          rcases hG with h' | h'
          · exact absurd (IScalar.eq_of_val_eq (by rw [h', hg32])) hGe
          · exact h'
        have fin : ∀ v : I32, (lo.val = L → v.val = if L > 0 then ((if H = 43 then 0 else H + 1 : ℕ) : ℤ)
            else ((if H = 0 then 43 else H - 1 : ℕ) : ℤ)) →
            (do
              let a2 ← Array.update g it.start v
              ok (ControlFlow.cont (it1, a2))) ⦃ r => match r with
              | .done y => it.start.val = 256 ∧ y = g
              | .cont x => it.start.val < 256 ∧ x.1.end.val = 256 ∧ x.1.start.val = it.start.val + 1 ∧
                ∃ v', (g.val[it.start.val]! = d0.val[it.start.val]! → it.start.val < 256 →
                  HintUsed G.val (h.val[it.start.val]!).val.toNat (a.val[it.start.val]!).val.toNat v') ∧
                  x.2 = Std.Array.set g it.start v' ⦄ := by
          intro v hv
          step as ⟨g1, hg1⟩
          obtain ⟨v', hv', hset⟩ := hgoal v (fun h => by omega) (fun _ h => by omega)
            (fun _ _ hl => by rw [hv hl]; split_ifs <;> simp)
          exact ⟨hj, by rw [he1]; exact he, hst, v', hv', hg1.trans hset⟩
        split
        · rename_i hpos
          split
          · rename_i h43
            simp only [bind_ok]
            refine fin 0#i32 ?_
            intro hl
            have : hi.val = 43 := by rw [h43]; rfl
            rw [if_pos (by rw [← hl]; exact hpos), if_pos (by omega)]
            rfl
          · rename_i h43
            have h43' : hi.val ≠ 43 := fun h => h43 (IScalar.eq_of_val_eq (by rw [h]; rfl))
            step as ⟨i2, hi2⟩
            refine fin i2 ?_
            intro hl
            rw [if_pos (by rw [← hl]; exact hpos), if_neg (by omega), hi2, hp1]
            push_cast; rfl
        · rename_i hpos
          split
          · rename_i h0
            simp only [bind_ok]
            refine fin 43#i32 ?_
            intro hl
            have : hi.val = 0 := by rw [h0]; rfl
            rw [if_neg (by rw [← hl]; exact hpos), if_pos (by omega)]
            rfl
          · rename_i h0
            have h0' : hi.val ≠ 0 := fun h => h0 (IScalar.eq_of_val_eq (by rw [h]; rfl))
            step as ⟨i2, hi2⟩
            refine fin i2 ?_
            intro hl
            rw [if_neg (by rw [← hl]; exact hpos), if_neg (by omega), hi2, hp1]
            push_cast
            omega
  · obtain ⟨rfl, -⟩ := ho
    simp only [WP.spec_ok, and_true]
    omega

/-- The in-place ML-DSA-65/87 hint use is s2n-bignum's `mldsa_use_hint_32`
on each coefficient, for canonical coefficients and hint bits. -/
theorem mldsa_poly_use_hint_32_spec (a h : Coeffs)
    (ha : ∀ i < 256, 0 ≤ (a.val[i]!).val ∧ (a.val[i]!).val < 8380417)
    (hh : ∀ i < 256, (h.val[i]!).val = 0 ∨ (h.val[i]!).val = 1) :
    mldsa_poly_use_hint_32 a h ⦃ out => ∀ i < 256,
      (out.val[i]!).val = ((holUseHint32 (h.val[i]!).val.toNat (a.val[i]!).val.toNat : ℕ) : ℤ) ⦄ := by
  unfold mldsa_poly_use_hint_32
  apply WP.spec_bind (use_hint_spec 261888#i32 (Or.inl rfl) a h ha hh)
  intro out hout
  exact (WP.spec_ok _).2 fun i hi => by
    have := hout i hi
    unfold HintUsed at this
    rwa [if_pos (show (261888#i32 : I32).val = 261888 from rfl)] at this

/-- The in-place ML-DSA-44 hint use is `mldsa_use_hint_88` on each coefficient. -/
theorem mldsa_poly_use_hint_88_spec (a h : Coeffs)
    (ha : ∀ i < 256, 0 ≤ (a.val[i]!).val ∧ (a.val[i]!).val < 8380417)
    (hh : ∀ i < 256, (h.val[i]!).val = 0 ∨ (h.val[i]!).val = 1) :
    mldsa_poly_use_hint_88 a h ⦃ out => ∀ i < 256,
      (out.val[i]!).val = ((holUseHint88 (h.val[i]!).val.toNat (a.val[i]!).val.toNat : ℕ) : ℤ) ⦄ := by
  unfold mldsa_poly_use_hint_88
  apply WP.spec_bind (use_hint_spec 95232#i32 (Or.inr rfl) a h ha hh)
  intro out hout
  exact (WP.spec_ok _).2 fun i hi => by
    have := hout i hi
    unfold HintUsed at this
    rwa [if_neg (by rw [show (95232#i32 : I32).val = 95232 from rfl]; decide)] at this

/-! ## `z`'s unpacking -/

open rind.spec (leNat)

/-- `m` bytes of a little-endian number from byte `s` are the number those
bytes encode (as `MlDsaPack.leNat_chunk`, which imports the AVX2 routines). -/
theorem leNat_chunk (l : List U8) (s m : ℕ) :
    leNat l / 2 ^ (8 * s) % 2 ^ (8 * m) = leNat ((l.drop s).take m) := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, MlKemCoding.leNat_testBit, MlKemCoding.leNat_testBit]
  by_cases ht : t < 8 * m
  · simp only [ht, decide_true, Bool.true_and]
    rw [show (t + 8 * s) / 8 = s + t / 8 by omega, show (t + 8 * s) % 8 = t % 8 by omega,
      List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_take,
      List.getElem?_drop, ite_eq_left (show t / 8 < m by omega)]
  · simp only [ht, decide_false, Bool.false_and]
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_take, ite_eq_right (show ¬ t / 8 < m by omega),
      Option.getD_none]
    exact (Nat.zero_testBit _).symm

theorem toNat_append {m n : ℕ} (x : BitVec m) (y : BitVec n) :
    (x ++ y).toNat = x.toNat * 2 ^ n + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]

/-- A `w`-bit field from bit `s` of a `c`-bit chunk from bit `o`. -/
theorem field_chunk (x o s w c : ℕ) (h : s + w ≤ c) :
    x / 2 ^ o % 2 ^ c / 2 ^ s % 2 ^ w = x / 2 ^ (o + s) % 2 ^ w := by
  apply Nat.eq_of_testBit_eq
  intro t
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases ht : t < w
  · simp [ht, show t + s < c by omega, Nat.add_assoc, Nat.add_comm s o]
  · simp [ht]

/-- The `w`-bit field of a chunk from bit `s`, widened to 32 bits. -/
theorem extract_toNat {n : ℕ} (x : BitVec n) (s w : ℕ) (hw : w ≤ 31) :
    ((x.extractLsb' s w).setWidth 32).toNat = x.toNat / 2 ^ s % 2 ^ w := by
  rw [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
      (Nat.pow_le_pow_right (by norm_num) (by omega)))]

/-- An `i32` whose bits, as a number, are below `2 ^ 31` holds that number. -/
theorem i32_val_of_lt (x : I32) (h : x.bv.toNat < 2 ^ 31) : x.val = x.bv.toNat := by
  show x.bv.toInt = _
  exact BitVec.toInt_eq_toNat_of_lt (by omega)

/-- Nine bytes, as the 72-bit number they encode little-endian. -/
theorem leNat_nine (b0 b1 b2 b3 b4 b5 b6 b7 b8 : U8) :
    leNat [b0, b1, b2, b3, b4, b5, b6, b7, b8] =
      (b8.bv ++ b7.bv ++ b6.bv ++ b5.bv ++ b4.bv ++ b3.bv ++ b2.bv ++ b1.bv ++ b0.bv).toNat := by
  simp only [leNat, List.map_cons, List.map_nil, Nat.ofDigits_cons, Nat.ofDigits_nil, toNat_append]
  simp only [UScalar.val]
  ring

/-- Five bytes, as the 40-bit number they encode little-endian. -/
theorem leNat_five (b0 b1 b2 b3 b4 : U8) :
    leNat [b0, b1, b2, b3, b4] = (b4.bv ++ b3.bv ++ b2.bv ++ b1.bv ++ b0.bv).toNat := by
  simp only [leNat, List.map_cons, List.map_nil, Nat.ofDigits_cons, Nat.ofDigits_nil, toNat_append]
  simp only [UScalar.val]
  ring

/-- `n` bytes of `l` from byte `s`, read one at a time. -/
theorem take_bytes (l : List U8) (s n : ℕ) (bs : List U8) (hn : bs.length = n) (h : s + n ≤ l.length)
    (hb : ∀ j < n, l[s + j]! = bs[j]!) : (l.drop s).take n = bs := by
  apply List.ext_getElem (by simp; omega)
  intro j hj _
  have hjn : j < n := by simp at hj; omega
  rw [List.getElem_take, List.getElem_drop, ← getElem!_pos l (s + j) (by omega), hb j hjn,
    getElem!_pos bs j (by omega)]

/-- `mldsa_polyz_unpack_17`'s four 18-bit fields of nine bytes. -/
theorem z17_fields (b0 b1 b2 b3 b4 b5 b6 b7 b8 : BitVec 8) :
    let X := b8 ++ b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0
    ((b0.setWidth 32 ||| b1.setWidth 32 <<< 8 ||| b2.setWidth 32 <<< 16) &&& 262143#32) =
        (X.extractLsb' 0 18).setWidth 32 ∧
      (((b2.setWidth 32).sshiftRight 2 ||| b3.setWidth 32 <<< 6 ||| b4.setWidth 32 <<< 14) &&& 262143#32) =
        (X.extractLsb' 18 18).setWidth 32 ∧
      (((b4.setWidth 32).sshiftRight 4 ||| b5.setWidth 32 <<< 4 ||| b6.setWidth 32 <<< 12) &&& 262143#32) =
        (X.extractLsb' 36 18).setWidth 32 ∧
      (((b6.setWidth 32).sshiftRight 6 ||| b7.setWidth 32 <<< 2 ||| b8.setWidth 32 <<< 10) &&& 262143#32) =
        (X.extractLsb' 54 18).setWidth 32 := by
  intro X
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i hi <;>
  simp only [X, BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth,
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getElem_sshiftRight] <;>
  interval_cases i <;> simp [BitVec.msb_setWidth]

/-- `mldsa_polyz_unpack_19`'s two 20-bit fields of five bytes. -/
theorem z19_fields (b0 b1 b2 b3 b4 : BitVec 8) :
    let X := b4 ++ b3 ++ b2 ++ b1 ++ b0
    ((b0.setWidth 32 ||| b1.setWidth 32 <<< 8 ||| b2.setWidth 32 <<< 16) &&& 1048575#32) =
        (X.extractLsb' 0 20).setWidth 32 ∧
      ((b2.setWidth 32).sshiftRight 4 ||| b3.setWidth 32 <<< 4 ||| b4.setWidth 32 <<< 12) =
        (X.extractLsb' 20 20).setWidth 32 := by
  intro X
  refine ⟨?_, ?_⟩ <;> ext i hi <;>
  simp only [X, BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth,
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getElem_sshiftRight] <;>
  interval_cases i <;> simp [BitVec.msb_setWidth]

/-- The 17-bit `z` unpacking: each coefficient is `2 ^ 17` less its 18-bit
field, least significant first. -/
theorem mldsa_polyz_unpack_17_spec (r : Coeffs) (b : Std.Array U8 576#usize) :
    mldsa_polyz_unpack_17 r b ⦃ r' => ∀ i < 256,
      (r'.val[i]!).val = 2 ^ 17 - ((leNat b.val / 2 ^ (18 * i) % 2 ^ 18 : ℕ) : ℤ) ⦄ := by
  unfold mldsa_polyz_unpack_17 mldsa_polyz_unpack_17_loop
  have hbl : b.val.length = 576 := b.property
  apply MlKemCoding.range_loop' (σ := Coeffs) 64
    (fun t (g : Coeffs) => ∀ p < 4 * t,
      (g.val[p]!).val = 2 ^ 17 - ((leNat b.val / 2 ^ (18 * p) % 2 ^ 18 : ℕ) : ℤ))
    _ (fun x => mldsa_polyz_unpack_17_loop.body b x.1 x.2) _
    { start := 0#usize, «end» := 64#usize } r (by simp) (by simp) (fun p hp => by simp at hp)
  rintro it g he hs hinv
  simp only
  unfold mldsa_polyz_unpack_17_loop.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    have hj : it.start.val < 64 := by omega
    unfold mldsa_polyz_unpack_17.GAMMA1
    step*
    all_goals try (rw [i26_post]; scalar_tac)
    have byte : ∀ (k : ℕ) (x : U8) (ix : Usize), ix.val = 9 * it.start.val + k → k < 9 →
        x = b.val[ix.val]! → b.val[9 * it.start.val + k]! = x := by
      intro k x ix hix hk hx
      rw [hx, hix]
    have hX : (i18.bv ++ i16.bv ++ i14.bv ++ i12.bv ++ i10.bv ++ i8.bv ++ i6.bv ++ i4.bv ++ i2.bv).toNat =
        leNat b.val / 2 ^ (72 * it.start.val) % 2 ^ 72 := by
      rw [← leNat_nine, show 72 * it.start.val = 8 * (9 * it.start.val) by ring,
        show (2 : ℕ) ^ 72 = 2 ^ (8 * 9) by norm_num, leNat_chunk]
      refine congrArg leNat (take_bytes _ _ 9 _ rfl (by omega) ?_).symm
      intro j hj9
      interval_cases j
      · exact byte 0 i2 i1 (by omega) (by omega) (by rw [i2_post, getElem!_pos b.val _ (by omega)])
      · exact byte 1 i4 i3 (by omega) (by omega) (by rw [i4_post, getElem!_pos b.val _ (by omega)])
      · exact byte 2 i6 i5 (by omega) (by omega) (by rw [i6_post, getElem!_pos b.val _ (by omega)])
      · exact byte 3 i8 i7 (by omega) (by omega) (by rw [i8_post, getElem!_pos b.val _ (by omega)])
      · exact byte 4 i10 i9 (by omega) (by omega) (by rw [i10_post, getElem!_pos b.val _ (by omega)])
      · exact byte 5 i12 i11 (by omega) (by omega) (by rw [i12_post, getElem!_pos b.val _ (by omega)])
      · exact byte 6 i14 i13 (by omega) (by omega) (by rw [i14_post, getElem!_pos b.val _ (by omega)])
      · exact byte 7 i16 i15 (by omega) (by omega) (by rw [i16_post, getElem!_pos b.val _ (by omega)])
      · exact byte 8 i18 i17 (by omega) (by omega) (by rw [i18_post, getElem!_pos b.val _ (by omega)])
    have hc : ∀ (y : I32) (x : U8), y = UScalar.hcast IScalarTy.I32 x → y.bv = x.bv.setWidth 32 := by
      intro y x h
      rw [h]
      exact UScalar.hcast_bv_eq IScalarTy.I32 x
    have e0 := hc b0 i2 b0_post
    have e1 := hc b1 i4 b1_post
    have e2 := hc b2 i6 b2_post
    have e3 := hc b3 i8 b3_post
    have e4 := hc b4 i10 b4_post
    have e5 := hc b5 i12 b5_post
    have e6 := hc b6 i14 b6_post
    have e7 := hc b7 i16 b7_post
    have e8 := hc b8 i18 b8_post
    obtain ⟨f0, f1, f2, f3⟩ := z17_fields i2.bv i4.bv i6.bv i8.bv i10.bv i12.bv i14.bv i16.bv i18.bv
    have h24 : i24.val = 2 ^ 17 := by
      rw [i24_post, show I32.size = 2 ^ 32 by simp [I32.size, I32.numBits, IScalarTy.numBits]]
      norm_num [Int.shiftLeft_eq]
    have field : ∀ (x y : I32) (s : ℕ), s + 18 ≤ 72 →
        x.bv = ((i18.bv ++ i16.bv ++ i14.bv ++ i12.bv ++ i10.bv ++ i8.bv ++ i6.bv ++ i4.bv ++ i2.bv).extractLsb'
          s 18).setWidth 32 → y = core.num.I32.wrapping_sub i24 x →
        y.val = 2 ^ 17 - ((leNat b.val / 2 ^ (18 * (4 * it.start.val) + s) % 2 ^ 18 : ℕ) : ℤ) := by
      intro x y s hs hx hy
      have hn := extract_toNat (i18.bv ++ i16.bv ++ i14.bv ++ i12.bv ++ i10.bv ++ i8.bv ++ i6.bv ++ i4.bv ++ i2.bv)
        s 18 (by norm_num)
      rw [← hx] at hn
      have hlt : x.bv.toNat < 2 ^ 18 := by rw [hn]; exact Nat.mod_lt _ (by norm_num)
      have hxv : x.val = ((leNat b.val / 2 ^ (18 * (4 * it.start.val) + s) % 2 ^ 18 : ℕ) : ℤ) := by
        rw [i32_val_of_lt x (by omega), hn, hX, field_chunk _ _ _ _ _ hs,
          show 18 * (4 * it.start.val) = 72 * it.start.val by ring]
      rw [hy, core.num.I32.wrapping_sub_val_eq, h24, hxv]
      have : (leNat b.val / 2 ^ (18 * (4 * it.start.val) + s) % 2 ^ 18 : ℕ) < 2 ^ 18 := Nat.mod_lt _ (by norm_num)
      exact bmod32 _ (by omega) (by omega)
    have v0 := field i23 i25 0 (by norm_num) (by
      simp only [i23_post1, i22_post1, i21_post1, i20_post1, i19_post1, e0, e1, e2]
      exact f0) i25_post
    have v1 := field i32 i33 18 (by norm_num) (by
      simp only [i32_post1, i31_post1, i30_post1, i29_post1, i28_post1, i27_post1, e2, e3, e4]
      exact f1) i33_post
    have v2 := field i40 i41 36 (by norm_num) (by
      simp only [i40_post1, i39_post1, i38_post1, i37_post1, i36_post1, i35_post1, e4, e5, e6]
      exact f2) i41_post
    have v3 := field i48 i49 54 (by norm_num) (by
      simp only [i48_post1, i47_post1, i46_post1, i45_post1, i44_post1, i43_post1, e6, e7, e8]
      exact f3) i49_post
    refine ⟨by rw [he1]; exact he, hst, hj, fun p hp => ?_⟩
    rw [hst] at hp
    rw [a3_post, a2_post, a1_post, a_post]
    simp only [Std.Array.set_val_eq]
    have hr : g.val.length = 256 := g.property
    have e26 : i26.val = 4 * it.start.val := i26_post
    have e34 : i34.val = 4 * it.start.val + 1 := by rw [i34_post, e26]
    have e42 : i42.val = 4 * it.start.val + 2 := by rw [i42_post, e26]
    have e50 : i50.val = 4 * it.start.val + 3 := by rw [i50_post, e26]
    rw [e26, e34, e42, e50]
    by_cases h3 : p = 4 * it.start.val + 3
    · subst h3
      rw [MlKemCoding.getElem!_set_self _ _ _ (by simp; omega), v3]
      congr 3
    rw [MlKemCoding.getElem!_set_ne _ _ _ _ (Ne.symm h3)]
    by_cases h2 : p = 4 * it.start.val + 2
    · subst h2
      rw [MlKemCoding.getElem!_set_self _ _ _ (by simp; omega), v2]
      congr 3
    rw [MlKemCoding.getElem!_set_ne _ _ _ _ (Ne.symm h2)]
    by_cases h1 : p = 4 * it.start.val + 1
    · subst h1
      rw [MlKemCoding.getElem!_set_self _ _ _ (by simp; omega), v1]
      congr 3
    rw [MlKemCoding.getElem!_set_ne _ _ _ _ (Ne.symm h1)]
    by_cases h0 : p = 4 * it.start.val
    · subst h0
      rw [MlKemCoding.getElem!_set_self _ _ _ (by simp; omega), v0, add_zero]
    rw [MlKemCoding.getElem!_set_ne _ _ _ _ (Ne.symm h0)]
    exact hinv p (by omega)
  · obtain ⟨rfl, -⟩ := ho
    simp only [WP.spec_ok]
    intro p hp
    exact hinv p (by omega)

/-- The 19-bit `z` unpacking: each coefficient is `2 ^ 19` less its 20-bit
field, least significant first. -/
theorem mldsa_polyz_unpack_19_spec (r : Coeffs) (b : Std.Array U8 640#usize) :
    mldsa_polyz_unpack_19 r b ⦃ r' => ∀ i < 256,
      (r'.val[i]!).val = 2 ^ 19 - ((leNat b.val / 2 ^ (20 * i) % 2 ^ 20 : ℕ) : ℤ) ⦄ := by
  unfold mldsa_polyz_unpack_19 mldsa_polyz_unpack_19_loop
  have hbl : b.val.length = 640 := b.property
  apply MlKemCoding.range_loop' (σ := Coeffs) 128
    (fun t (g : Coeffs) => ∀ p < 2 * t,
      (g.val[p]!).val = 2 ^ 19 - ((leNat b.val / 2 ^ (20 * p) % 2 ^ 20 : ℕ) : ℤ))
    _ (fun x => mldsa_polyz_unpack_19_loop.body b x.1 x.2) _
    { start := 0#usize, «end» := 128#usize } r (by simp) (by simp) (fun p hp => by simp at hp)
  rintro it g he hs hinv
  simp only
  unfold mldsa_polyz_unpack_19_loop.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    have hj : it.start.val < 128 := by omega
    unfold mldsa_polyz_unpack_19.GAMMA1
    step*
    all_goals try (rw [i18_post]; scalar_tac)
    have byte : ∀ (k : ℕ) (x : U8) (ix : Usize), ix.val = 5 * it.start.val + k → k < 5 →
        x = b.val[ix.val]! → b.val[5 * it.start.val + k]! = x := by
      intro k x ix hix hk hx
      rw [hx, hix]
    have hX : (i10.bv ++ i8.bv ++ i6.bv ++ i4.bv ++ i2.bv).toNat =
        leNat b.val / 2 ^ (40 * it.start.val) % 2 ^ 40 := by
      rw [← leNat_five, show 40 * it.start.val = 8 * (5 * it.start.val) by ring,
        show (2 : ℕ) ^ 40 = 2 ^ (8 * 5) by norm_num, leNat_chunk]
      refine congrArg leNat (take_bytes _ _ 5 _ rfl (by omega) ?_).symm
      intro j hj5
      interval_cases j
      · exact byte 0 i2 i1 (by omega) (by omega) (by rw [i2_post, getElem!_pos b.val _ (by omega)])
      · exact byte 1 i4 i3 (by omega) (by omega) (by rw [i4_post, getElem!_pos b.val _ (by omega)])
      · exact byte 2 i6 i5 (by omega) (by omega) (by rw [i6_post, getElem!_pos b.val _ (by omega)])
      · exact byte 3 i8 i7 (by omega) (by omega) (by rw [i8_post, getElem!_pos b.val _ (by omega)])
      · exact byte 4 i10 i9 (by omega) (by omega) (by rw [i10_post, getElem!_pos b.val _ (by omega)])
    have hc : ∀ (y : I32) (x : U8), y = UScalar.hcast IScalarTy.I32 x → y.bv = x.bv.setWidth 32 := by
      intro y x h
      rw [h]
      exact UScalar.hcast_bv_eq IScalarTy.I32 x
    have e0 := hc b0 i2 b0_post
    have e1 := hc b1 i4 b1_post
    have e2 := hc b2 i6 b2_post
    have e3 := hc b3 i8 b3_post
    have e4 := hc b4 i10 b4_post
    obtain ⟨f0, f1⟩ := z19_fields i2.bv i4.bv i6.bv i8.bv i10.bv
    have h16 : i16.val = 2 ^ 19 := by
      rw [i16_post, show I32.size = 2 ^ 32 by simp [I32.size, I32.numBits, IScalarTy.numBits]]
      norm_num [Int.shiftLeft_eq]
    have field : ∀ (x y : I32) (s : ℕ), s + 20 ≤ 40 →
        x.bv = ((i10.bv ++ i8.bv ++ i6.bv ++ i4.bv ++ i2.bv).extractLsb' s 20).setWidth 32 →
        y = core.num.I32.wrapping_sub i16 x →
        y.val = 2 ^ 19 - ((leNat b.val / 2 ^ (20 * (2 * it.start.val) + s) % 2 ^ 20 : ℕ) : ℤ) := by
      intro x y s hs hx hy
      have hn := extract_toNat (i10.bv ++ i8.bv ++ i6.bv ++ i4.bv ++ i2.bv) s 20 (by norm_num)
      rw [← hx] at hn
      have hlt : x.bv.toNat < 2 ^ 20 := by rw [hn]; exact Nat.mod_lt _ (by norm_num)
      have hxv : x.val = ((leNat b.val / 2 ^ (20 * (2 * it.start.val) + s) % 2 ^ 20 : ℕ) : ℤ) := by
        rw [i32_val_of_lt x (by omega), hn, hX, field_chunk _ _ _ _ _ hs,
          show 20 * (2 * it.start.val) = 40 * it.start.val by ring]
      rw [hy, core.num.I32.wrapping_sub_val_eq, h16, hxv]
      have : (leNat b.val / 2 ^ (20 * (2 * it.start.val) + s) % 2 ^ 20 : ℕ) < 2 ^ 20 := Nat.mod_lt _ (by norm_num)
      exact bmod32 _ (by omega) (by omega)
    have v0 := field i15 i17 0 (by norm_num) (by
      simp only [i15_post1, i14_post1, i13_post1, i12_post1, i11_post1, e0, e1, e2]
      exact f0) i17_post
    have v1 := field i23 i24 20 (by norm_num) (by
      simp only [i23_post1, i22_post1, i21_post1, i20_post1, i19_post1, e2, e3, e4]
      exact f1) i24_post
    refine ⟨by rw [he1]; exact he, hst, hj, fun p hp => ?_⟩
    rw [hst] at hp
    rw [a1_post, a_post]
    simp only [Std.Array.set_val_eq]
    have hr : g.val.length = 256 := g.property
    have e18 : i18.val = 2 * it.start.val := i18_post
    have e25 : i25.val = 2 * it.start.val + 1 := by rw [i25_post, e18]
    rw [e18, e25]
    by_cases h1 : p = 2 * it.start.val + 1
    · subst h1
      rw [MlKemCoding.getElem!_set_self _ _ _ (by simp; omega), v1]
      congr 3
    rw [MlKemCoding.getElem!_set_ne _ _ _ _ (Ne.symm h1)]
    by_cases h0 : p = 2 * it.start.val
    · subst h0
      rw [MlKemCoding.getElem!_set_self _ _ _ (by simp; omega), v0, add_zero]
    rw [MlKemCoding.getElem!_set_ne _ _ _ _ (Ne.symm h0)]
    exact hinv p (by omega)
  · obtain ⟨rfl, -⟩ := ho
    simp only [WP.spec_ok]
    intro p hp
    exact hinv p (by omega)

/-! ## The pointwise products -/

/-- Natural order needs no permutation. -/
theorem mldsa_nttunpack_spec (a : Coeffs) : mldsa_nttunpack a ⦃ r => r = a ⦄ := by
  unfold mldsa_nttunpack
  exact (WP.spec_ok _).2 rfl

/-- The pointwise product is each pair of coefficients' product times
`2 ^ -32`, for coefficients at most `9q - 1` in magnitude, and leaves them at
most `q - 1`. -/
theorem mldsa_pointwise_spec (c a b : Coeffs)
    (ha : ∀ i < 256, |(a.val[i]!).val| ≤ 75423752) (hb : ∀ i < 256, |(b.val[i]!).val| ≤ 75423752) :
    mldsa_pointwise c a b ⦃ r => ∀ i < 256,
      (r.val[i]!).val * 2 ^ 32 ≡ (a.val[i]!).val * (b.val[i]!).val [ZMOD 8380417] ∧
        |(r.val[i]!).val| ≤ 8380416 ⦄ := by
  unfold mldsa_pointwise mldsa_pointwise_loop
  have hal : a.val.length = 256 := a.property
  have hbl : b.val.length = 256 := b.property
  apply MlKemCoding.range_loop' (σ := Coeffs × Coeffs × Coeffs) 256
    (fun t s => s.2.1 = a ∧ s.2.2 = b ∧
      (∀ i < t, (s.1.val[i]!).val * 2 ^ 32 ≡ (a.val[i]!).val * (b.val[i]!).val [ZMOD 8380417] ∧
        |(s.1.val[i]!).val| ≤ 8380416))
    _ (fun x => low.generic.mldsa_poly.mldsa_pointwise_loop.body x.1 x.2.1 x.2.2.1 x.2.2.2) _
    { start := 0#usize, «end» := 256#usize } (c, a, b) (by simp) (by simp)
    ⟨rfl, rfl, fun i hi => by simp at hi⟩
  · rintro it ⟨g, a', b'⟩ he hs ⟨rfl, rfl, hinv⟩
    simp only
    unfold mldsa_pointwise_loop.body
    step as ⟨o', it1, ho, he1⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      have hj : it.start.val < 256 := by omega
      have hgl : g.val.length = 256 := g.property
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      have hal' : a'.val.length = 256 := a'.property
      have hbl' : b'.val.length = 256 := b'.property
      have hxe : a'.val[it.start.val]! = x := by rw [hx, getElem!_pos a'.val _ (by omega)]
      have hye : b'.val[it.start.val]! = y := by rw [hy, getElem!_pos b'.val _ (by omega)]
      have hxb := abs_le.mp (ha _ hj)
      have hyb := abs_le.mp (hb _ hj)
      rw [hxe] at hxb
      rw [hye] at hyb
      have hxy : |x.val * y.val| < 2 ^ 31 * 8380417 := by
        rw [abs_mul]
        calc |x.val| * |y.val| ≤ 75423752 * 75423752 :=
              mul_le_mul (abs_le.mpr hxb) (abs_le.mpr hyb) (abs_nonneg _) (by norm_num)
          _ < _ := by norm_num
      step with fqmul_spec x y hxy as ⟨z, hz, hz'⟩
      step as ⟨g1, hg1⟩
      have H : ∀ k < it1.start.val, (g1.val[k]!).val * 2 ^ 32 ≡
          (a'.val[k]!).val * (b'.val[k]!).val [ZMOD 8380417] ∧ |(g1.val[k]!).val| ≤ 8380416 := by
        intro k hk
        rw [hg1, Std.Array.set_val_eq, set_getElem! _ _ _ (by omega)]
        by_cases hke : it.start.val = k
        · subst hke
          rw [ite_eq_left rfl, hxe, hye]
          exact ⟨hz, hz'⟩
        · rw [ite_eq_right hke]
          exact hinv k (by omega)
      refine ⟨by rw [he1]; exact he, hst, hj, ?_⟩
      first | exact ⟨rfl, rfl, H⟩ | exact H
    · obtain ⟨rfl, -⟩ := ho
      simp only [WP.spec_ok]
      intro i hi
      exact hinv i (by omega)

/-- The inner sum of the multiply-accumulate, over the rows up to `k`. -/
def accSum (a b : Slice MldsaPoly) (j k : ℕ) : ℤ :=
  ∑ r ∈ Finset.range k, ((a.val[r]!).val[j]!).val * ((b.val[r]!).val[j]!).val

/-- Each partial sum of at most seven rows' products is bounded. -/
theorem accSum_bound (a b : Slice MldsaPoly) (j : ℕ)
    (ha : ∀ k < a.length, |((a.val[k]!).val[j]!).val| ≤ 8380416)
    (hb : ∀ k < a.length, |((b.val[k]!).val[j]!).val| ≤ 75423752) :
    ∀ n ≤ a.length, |accSum a b j n| ≤ n * (8380416 * 75423752) := by
  intro n hn
  induction n with
  | zero => simp [accSum]
  | succ n ih =>
    have h1 := ih (by omega)
    have h2 : |((a.val[n]!).val[j]!).val * ((b.val[n]!).val[j]!).val| ≤ 8380416 * 75423752 := by
      rw [abs_mul]
      exact mul_le_mul (ha n (by omega)) (hb n (by omega)) (abs_nonneg _) (by norm_num)
    unfold accSum at h1 ⊢
    rw [Finset.sum_range_succ]
    exact le_trans (abs_add_le _ _) (by push_cast; linarith)

/-- The inner loop of the multiply-accumulate sums each row's product of the
coefficients at `j`. -/
theorem acc_inner_spec (a b : Slice MldsaPoly) (j : Usize) (hj : j.val < 256)
    (hab : a.length = b.length) (hL : a.length ≤ 7)
    (ha : ∀ k < a.length, |((a.val[k]!).val[j.val]!).val| ≤ 8380416)
    (hb : ∀ k < b.length, |((b.val[k]!).val[j.val]!).val| ≤ 75423752) :
    mldsa_pointwise_acc_loop0_loop0 { start := 0#usize, «end» := Slice.len a } a b j 0#i64
      ⦃ t => t.val = accSum a b j.val a.length ⦄ := by
  unfold mldsa_pointwise_acc_loop0_loop0
  have hterm : ∀ k < a.length, |((a.val[k]!).val[j.val]!).val * ((b.val[k]!).val[j.val]!).val| ≤
      8380416 * 75423752 := fun k hk => by
    rw [abs_mul]
    exact mul_le_mul (ha k hk) (hb k (by omega)) (abs_nonneg _) (by norm_num)
  have hsum := accSum_bound a b j.val ha (fun k hk => hb k (by omega))
  apply MlKemCoding.range_loop' (σ := I64) a.length (fun t s => s.val = accSum a b j.val t) _
    (fun x => mldsa_pointwise_acc_loop0_loop0.body a b j x.1 x.2) _
    { start := 0#usize, «end» := Slice.len a } 0#i64 (by simp) (by simp) (by simp [accSum])
  rintro it t he hs ht
  simp only
  unfold mldsa_pointwise_acc_loop0_loop0.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    have hk : it.start.val < a.length := by omega
    step as ⟨ra, hra⟩
    step as ⟨x, hx⟩
    step as ⟨x64, hx64⟩
    step as ⟨rb, hrb⟩
    step as ⟨y, hy⟩
    step as ⟨y64, hy64⟩
    have hral : ra.val.length = 256 := ra.property
    have hrbl : rb.val.length = 256 := rb.property
    have hka : it.start.val < a.val.length := by simpa using hk
    have hkb : it.start.val < b.val.length := by simp [Slice.length] at hab; omega
    have hxe : ((a.val[it.start.val]!).val[j.val]!) = x := by
      rw [hx, getElem!_pos a.val _ hka, ← hra, getElem!_pos ra.val _ (by omega)]
    have hye : ((b.val[it.start.val]!).val[j.val]!) = y := by
      rw [hy, getElem!_pos b.val _ hkb, ← hrb, getElem!_pos rb.val _ (by omega)]
    have hxyb := hterm _ hk
    rw [hxe, hye] at hxyb
    have hxyb' := abs_le.mp hxyb
    step as ⟨p, hp⟩
    have hpv : p.val = x.val * y.val := by
      rw [hp, core.num.I64.wrapping_mul_val_eq]
      simp only [hx64, hy64, IScalar.cast_val_eq,
        IScalar.val_mod_pow_greater_numBits _ _ (by decide : IScalarTy.I32.numBits ≤ IScalarTy.I64.numBits)]
      exact bmod64 _ (by omega) (by omega)
    step as ⟨t1, ht1⟩
    have hs1 := abs_le.mp (hsum (it.start.val + 1) (by omega))
    have hsum1 : accSum a b j.val (it.start.val + 1) = accSum a b j.val it.start.val + x.val * y.val := by
      unfold accSum; rw [Finset.sum_range_succ, hxe, hye]
    refine ⟨by rw [he1]; exact he, hst, hk, ?_⟩
    rw [ht1, core.num.I64.wrapping_add_val_eq, hpv, ht, hst, hsum1]
    rw [hsum1] at hs1
    exact bmod64 _ (by push_cast at hs1; omega) (by push_cast at hs1; omega)
  · obtain ⟨rfl, -⟩ := ho
    simp only [WP.spec_ok]
    have : it.start.val = a.length := by omega
    rw [ht, this]

/-- For 4, 5, or 7 rows, each output coefficient is the rows' products,
summed, times `2 ^ -32` mod `q`, in `[-q + 1, q - 1]`. -/
theorem mldsa_pointwise_acc_spec (c : Coeffs) (a b : Slice MldsaPoly)
    (hab : a.length = b.length) (hL : a.length = 4 ∨ a.length = 5 ∨ a.length = 7)
    (ha : ∀ k < a.length, ∀ j < 256, |((a.val[k]!).val[j]!).val| ≤ 8380416)
    (hb : ∀ k < b.length, ∀ j < 256, |((b.val[k]!).val[j]!).val| ≤ 75423752) :
    mldsa_pointwise_acc c a b ⦃ out => ∀ i < 256,
      (out.val[i]!).val * 2 ^ 32 ≡ ∑ k ∈ Finset.range a.length,
        ((a.val[k]!).val[i]!).val * ((b.val[k]!).val[i]!).val [ZMOD 8380417] ∧
      |(out.val[i]!).val| ≤ 8380416 ⦄ := by
  unfold mldsa_pointwise_acc
  have hlen : Slice.len a = Slice.len b := UScalar.eq_of_val_eq (by simp [hab])
  simp only [massert, hlen, ite_true, bind_ok]
  unfold mldsa_pointwise_acc_loop0
  have hL7 : a.length ≤ 7 := by omega
  apply MlKemCoding.range_loop' (σ := Coeffs) 256
    (fun t (g : Coeffs) => ∀ i < t, (g.val[i]!).val * 2 ^ 32 ≡ accSum a b i a.length [ZMOD 8380417] ∧
      |(g.val[i]!).val| ≤ 8380416)
    _ (fun x => mldsa_pointwise_acc_loop0.body a b x.1 x.2) _
    { start := 0#usize, «end» := 256#usize } c (by simp) (by simp) (fun i hi => by simp at hi)
  rintro it g he hs hinv
  simp only
  unfold mldsa_pointwise_acc_loop0.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    have hj : it.start.val < 256 := by omega
    have hgl : g.val.length = 256 := g.property
    step with acc_inner_spec a b it.start hj hab hL7 (fun k hk => ha k hk _ hj)
      (fun k hk => hb k hk _ hj) as ⟨t, ht⟩
    have hsb : |accSum a b it.start.val a.length| < 2 ^ 31 * 8380417 := by
      have := accSum_bound a b it.start.val (fun k hk => ha k hk _ hj)
        (fun k hk => hb k (by omega) _ hj) a.length le_rfl
      have h7 : (a.length : ℤ) ≤ 7 := by exact_mod_cast hL7
      calc _ ≤ (a.length : ℤ) * (8380416 * 75423752) := by exact_mod_cast this
        _ ≤ 7 * (8380416 * 75423752) := by nlinarith
        _ < _ := by norm_num
    step with montgomery_reduce_spec t (by rw [ht]; exact hsb) as ⟨z, hz, hz'⟩
    step as ⟨g1, hg1⟩
    refine ⟨by rw [he1]; exact he, hst, hj, fun k hk => ?_⟩
    rw [hg1, Std.Array.set_val_eq, set_getElem! _ _ _ (by omega)]
    by_cases hke : it.start.val = k
    · subst hke
      rw [ite_eq_left rfl, ← ht]
      exact ⟨hz, hz'⟩
    · rw [ite_eq_right hke]
      exact hinv k (by omega)
  · obtain ⟨rfl, -⟩ := ho
    simp only [WP.spec_ok]
    intro i hi
    exact hinv i (by omega)

end rind.x86_64.MlDsaPortable
