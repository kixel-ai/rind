module
public import Rind.Armv7.Bignum
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.rsa rind.armv7.rsa

/-! One extra base-2³² reduction after the integer Montgomery routine
writes an odd number of limbs. The high half of the last Rust word still
belongs to the old destination, so the assembly postcondition says nothing
about it. -/

namespace rind.armv7.mont

private theorem low_eq : low.arm.mont.LOW = ok 4294967295#u64 := by
  unfold low.arm.mont.LOW
  congr 1

private theorem mask (a : U64) : (a &&& 4294967295#u64).val = a.val % 2 ^ 32 := by
  rw [UScalar.val_and, show (4294967295#u64).val = 2 ^ 32 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]

private theorem mac (u a b c : Nat) (hu : u < 2 ^ 32) (ha : a < 2 ^ 32)
    (hb : b < 2 ^ 32) (hc : c < 2 ^ 32) :
    ((u * a % 2 ^ 64 + b) % 2 ^ 64 + c) % 2 ^ 64 = u * a + b + c := by
  have h : u * a ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
  omega

/-- Both half-word multiply-adds fit. The low limb and the unmasked high
sum together represent the exact product plus both addends. -/
theorem reduce_word_spec (z m u c : U64) (hu : u.val < 2 ^ 32) (hc : c.val < 2 ^ 32) :
    low.arm.mont.reduce_word z m u c ⦃ r =>
      r.1.val % 2 ^ 32 + 2 ^ 32 * r.2.val = z.val + u.val * m.val + c.val ⦄ := by
  have hm : m.val < 2 ^ 64 := m.hBounds
  have hz : z.val < 2 ^ 64 := z.hBounds
  unfold low.arm.mont.reduce_word
  simp only [low_eq, lift, bind_ok]
  step as ⟨mh, hmh, _⟩
  step as ⟨zh, hzh, _⟩
  step as ⟨carry, hcarry, _⟩
  have em : mh.val = m.val / 2 ^ 32 := by rw [hmh]; simp [Nat.shiftRight_eq_div_pow]
  have ez : zh.val = z.val / 2 ^ 32 := by rw [hzh]; simp [Nat.shiftRight_eq_div_pow]
  have ec : carry.val = (u.val * (m.val % 2 ^ 32) + z.val % 2 ^ 32 + c.val) / 2 ^ 32 := by
    rw [hcarry]
    simp only [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, mask,
      UScalar.size, UScalarTy.numBits, Nat.shiftRight_eq_div_pow]
    rw [mac _ _ _ _ hu (by omega) (by omega) hc]
  have hc' : carry.val < 2 ^ 32 := by
    rw [hcarry]
    have bound : ∀ x : U64, x.val >>> 32 < 2 ^ 32 := by
      intro x
      have : x.val < 2 ^ 64 := x.hBounds
      rw [Nat.shiftRight_eq_div_pow]; omega
    exact bound _
  simp only [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq,
    mask, UScalar.size, UScalarTy.numBits]
  rw [mac _ _ _ _ hu (by omega) (by omega) hc, mac _ _ _ _ hu (by omega) (by omega) hc', em, ez, ec]
  have h := congrArg (u.val * ·) (Nat.mod_add_div m.val (2 ^ 32))
  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm u.val (2 ^ 32), Nat.mul_assoc] at h
  omega

private theorem join_halves (hi lo shifted : U64)
    (hs : shifted.val = (lo.val <<< 32) % 2 ^ 64) :
    ((hi &&& 4294967295#u64) ||| shifted).val = hi.val % 2 ^ 32 + 2 ^ 32 * (lo.val % 2 ^ 32) := by
  have he : shifted.val = (lo.val % 2 ^ 32) <<< 32 := by
    rw [hs, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    omega
  rw [UScalar.val_or, mask, he, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (by omega),
    Nat.shiftLeft_eq, Nat.add_comm, Nat.mul_comm]

private theorem prefix_set (z : List U64) (i : Nat) (a : U64) (hi : i < z.length) :
    wordsNat ((z.set i a).take (i + 1)) = wordsNat (z.take i) + 2 ^ (64 * i) * a.val := by
  rw [wordsNat_take_succ' _ _ (by simpa), List.take_set_of_le (by omega),
    getElem!_pos _ _ (by simpa), List.getElem_set_self]

private theorem advance (i out hi lo next x m u a b : Nat) (hi1 : 1 ≤ i)
    (h : 2 ^ 32 * (out + 2 ^ (64 * (i - 1)) * hi) = x + u * m)
    (hw : lo % 2 ^ 32 + 2 ^ 32 * next = a + u * b + hi / 2 ^ 32) :
    2 ^ 32 * (out + 2 ^ (64 * (i - 1)) * (hi % 2 ^ 32 + 2 ^ 32 * (lo % 2 ^ 32)) +
      2 ^ (64 * i) * next) = (x + 2 ^ (64 * i) * a) + u * (m + 2 ^ (64 * i) * b) := by
  rw [show 64 * i = 64 * (i - 1) + 64 by omega, pow_add]
  have hd := Nat.mod_add_div hi (2 ^ 32)
  zify at *
  linear_combination h + (2 ^ (64 * (i - 1)) : Int) * 2 ^ 64 * hw +
    (2 ^ (64 * (i - 1)) : Int) * 2 ^ 32 * hd

/-- After reading i words, i − 1 output words are complete. The high sum
holds the pending half-word and the carry into the unread suffix. -/
private def Inv (x m : Slice U64) (u : U64) (i : Nat) (z : Slice U64) (hi : U64) : Prop :=
  1 ≤ i ∧ i ≤ m.length ∧ z.length = m.length ∧
    (∀ j, i ≤ j → z.val[j]! = x.val[j]!) ∧
    2 ^ 32 * (wordsNat (z.val.take (i - 1)) + 2 ^ (64 * (i - 1)) * hi.val) =
      wordsNat (x.val.take i) + u.val * wordsNat (m.val.take i)

private theorem rest_loop (x m : Slice U64) (u hi : U64) (hx : x.length = m.length)
    (hu : u.val < 2 ^ 32) (h : Inv x m u 1 x hi) :
    low.arm.mont.reduce_rest_loop { start := 1#usize, «end» := m.len } x m u hi ⦃ r =>
      Inv x m u m.length r.1 r.2 ⦄ := by
  unfold low.arm.mont.reduce_rest_loop
  apply loop.spec_decr_nat (fun q => m.length - q.1.start.val)
    (fun q : core.ops.range.Range Usize × Slice U64 × U64 =>
      q.1.end.val = m.length ∧ Inv x m u q.1.start.val q.2.1 q.2.2)
  · rintro ⟨it, z, a⟩ ⟨he, hi1, hi2, hz, hd, hv⟩
    simp only at he hi1 hi2 hz hd hv
    unfold low.arm.mont.reduce_rest_loop.body
    step as ⟨op, it1, hop, hend⟩
    cases op with
    | none =>
      have e : it.start.val = m.length := by split at hop <;> simp at hop; omega
      simp only [WP.spec_ok]
      exact ⟨by omega, le_rfl, hz, by rwa [e] at hd, by rwa [e] at hv⟩
    | some j =>
      have hl : it.start.val < it.end.val := by by_contra hn; simp [hn] at hop
      simp only [hl, ↓reduceIte, Option.some.injEq] at hop
      obtain ⟨rfl, hs⟩ := hop
      rw [he] at hl
      have hzl : z.val.length = m.length := hz
      have hxl : x.val.length = m.length := hx
      have hml : m.val.length = m.length := rfl
      step as ⟨w, hw⟩
      step as ⟨b, hb⟩
      step as ⟨c, hc, _⟩
      have hcv : c.val = a.val / 2 ^ 32 := by rw [hc]; simp [Nat.shiftRight_eq_div_pow]
      have ha : a.val < 2 ^ 64 := a.hBounds
      step with reduce_word_spec w b u c hu (by omega) as ⟨lo, next, hnext⟩
      simp only [low_eq, lift, bind_ok]
      step as ⟨shifted, hshift, _⟩
      step as ⟨p, hp⟩
      step as ⟨s, hset⟩
      have hsval : s.val = z.val.set (it.start.val - 1) ((a &&& 4294967295#u64) ||| shifted) := by
        rw [hset, Slice.set_val_eq, hp]
      refine ⟨by rw [hend, he], ⟨by omega, by omega, by rw [hset, Slice.set_length, hz], ?_, ?_⟩, by omega⟩
      · intro j hj
        rw [hsval, ← hd j (by omega), List.getElem!_eq_getElem?_getD, List.getElem?_set,
          ite_eq_right (by omega), List.getElem!_eq_getElem?_getD]
      · rw [hw, ← getElem!_pos, hd _ le_rfl, hb, ← getElem!_pos, hcv] at hnext
        rw [hs, Nat.add_sub_cancel, hsval]
        have hj := join_halves a lo shifted (by rw [hshift]; simp [u64_size])
        have hpref := prefix_set z.val (it.start.val - 1) ((a &&& 4294967295#u64) ||| shifted) (by omega)
        rw [show it.start.val - 1 + 1 = it.start.val by omega, hj] at hpref
        rw [hpref,
          wordsNat_take_succ' x.val _ (by omega), wordsNat_take_succ' m.val _ (by omega)]
        exact advance _ _ _ _ _ _ _ _ _ _ hi1 hv hnext
  · exact ⟨by simp, h⟩

private theorem last (z : List U64) (i : Nat) (h : z.length = i + 1) :
    wordsNat z = wordsNat (z.take i) + 2 ^ (64 * i) * z[i]!.val ∧
    wordsNat (z.take i) < 2 ^ (64 * i) := by
  have e := wordsNat_take_succ' z i (by omega)
  rw [List.take_of_length_le (by omega)] at e
  exact ⟨e, by simpa [List.length_take, Nat.min_eq_left (show i ≤ z.length by omega)]
    using wordsNat_lt' (z.take i)⟩

private theorem write_last (z : List U64) (i : Nat) (a : U64) (h : z.length = i + 1) :
    wordsNat (z.set i a) = wordsNat (z.take i) + 2 ^ (64 * i) * a.val := by
  have e := prefix_set z i a (by omega)
  rw [List.take_of_length_le (by simp [h])] at e
  exact e

private theorem short (i : Nat) : 2 ^ (32 * (2 * (i + 1) - 1)) = 2 ^ (64 * i) * 2 ^ 32 := by
  rw [show 32 * (2 * (i + 1) - 1) = 64 * i + 32 by omega, pow_add]

private theorem fits (p a b : Nat) (ha : a < p) (hb : b < 2 ^ 32) :
    a + p * b < p * 2 ^ 32 := by
  have := Nat.mul_le_mul_left p (show b + 1 ≤ 2 ^ 32 by omega)
  rw [Nat.mul_add, Nat.mul_one] at this
  omega

theorem short_bound (m : List U64) (i : Nat) (h : m.length = i + 1) (ht : m[i]!.val < 2 ^ 32) :
    wordsNat m < 2 ^ (32 * (2 * m.length - 1)) := by
  rw [h, short, (last m i h).1]
  exact fits _ _ _ (last m i h).2 ht

private theorem mask_last (z : List U64) (i : Nat) (h : z.length = i + 1) :
    wordsNat (z.set i (z[i]! &&& 4294967295#u64)) = wordsNat z % 2 ^ (32 * (2 * (i + 1) - 1)) := by
  obtain ⟨e, hl⟩ := last z i h
  rw [write_last _ _ _ h, mask, short, e]
  generalize 2 ^ (64 * i) = p at *
  generalize z[i]!.val = a at *
  have hd : p * a = p * (a % 2 ^ 32) + p * 2 ^ 32 * (a / 2 ^ 32) := by
    rw [Nat.mul_assoc, ← Nat.mul_add, Nat.mod_add_div]
  rw [hd, ← Nat.add_assoc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (fits _ _ _ hl (by omega))]

private theorem initial (x m : List U64) (n0 u lo hi : Nat) (hx : 0 < x.length) (hm : 0 < m.length)
    (hn : (wordsNat m * n0 + 1) % 2 ^ 32 = 0) (hu : u = x[0]!.val % 2 ^ 32 * n0 % 2 ^ 32)
    (hw : lo % 2 ^ 32 + 2 ^ 32 * hi = x[0]!.val + u * m[0]!.val) :
    2 ^ 32 * hi = wordsNat (x.take 1) + u * wordsNat (m.take 1) := by
  have first (l : List U64) (h : 0 < l.length) : wordsNat (l.take 1) = l[0]!.val := by
    simpa [wordsNat_nil] using wordsNat_take_succ' l 0 h
  have em := (first m hm).symm
  rw [wordsNat_take_mod] at em
  have hm0 : m[0]!.val ≡ wordsNat m [MOD 2 ^ 32] := by
    rw [em]; exact Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ (64 * 1))
  have eu : u ≡ x[0]!.val * n0 [MOD 2 ^ 32] := by
    rw [hu, Nat.mod_mul_mod]; exact Nat.mod_mod _ _
  have hz : x[0]!.val + u * m[0]!.val ≡ 0 [MOD 2 ^ 32] := calc
    _ ≡ x[0]!.val + x[0]!.val * n0 * wordsNat m [MOD 2 ^ 32] := (eu.mul hm0).add_left _
    _ = x[0]!.val * (wordsNat m * n0 + 1) := by ring
    _ ≡ 0 [MOD 2 ^ 32] := by
      simpa using (show wordsNat m * n0 + 1 ≡ 0 [MOD 2 ^ 32] from hn).mul_left x[0]!.val
  rw [first x hx, first m hm]
  unfold Nat.ModEq at hz
  omega

private theorem result_lt (x m u t : Nat) (hx : x < m) (hu : u < 2 ^ 32)
    (h : 2 ^ 32 * t = x + u * m) : t < m := by
  have h1 := Nat.mul_le_mul_right m (show u + 1 ≤ 2 ^ 32 by omega)
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

private theorem finish (x m : Slice U64) (u hi : U64) (hx : x.length = m.length)
    (hu : u.val < 2 ^ 32) (h : Inv x m u 1 x hi) (hlt : wordsNat x.val < wordsNat m.val)
    (hm : wordsNat m.val < 2 ^ (32 * (2 * m.length - 1))) :
    low.arm.mont.reduce_rest x m u hi ⦃ r =>
      r.length = m.length ∧ wordsNat r.val < wordsNat m.val ∧
      wordsNat r.val * 2 ^ 32 % wordsNat m.val = wordsNat x.val % wordsNat m.val ⦄ := by
  have hlen := h.2.1
  unfold low.arm.mont.reduce_rest
  step with rest_loop x m u hi hx hu h as ⟨z, a, hinv⟩
  obtain ⟨-, -, hz, -, he⟩ := hinv
  have hxl : x.val.length = m.length := hx
  have hml : m.val.length = m.length := rfl
  rw [List.take_of_length_le (show x.val.length ≤ m.length by omega),
    List.take_of_length_le (show m.val.length ≤ m.length by omega)] at he
  have ht := result_lt _ _ _ _ hlt hu he
  have hshort : 2 ^ (32 * (2 * m.length - 1)) = 2 ^ (64 * (m.length - 1)) * 2 ^ 32 := by
    simpa [Nat.sub_add_cancel hlen] using short (m.length - 1)
  rw [hshort] at hm
  have ha : a.val < 2 ^ 32 := by
    by_contra! hn
    have := Nat.mul_le_mul_left (2 ^ (64 * (m.length - 1))) hn
    omega
  step as ⟨i, hi⟩
  simp only [low_eq, lift, bind_ok]
  step as ⟨r, hr⟩
  have hzl : z.val.length = m.length := hz
  refine ⟨by rw [hr, Slice.set_length, hz], ?_⟩
  rw [hr, Slice.set_val_eq, hi, Slice.len_val, write_last _ _ _ (by omega), mask, Nat.mod_eq_of_lt ha]
  exact ⟨ht, redc_mod (by rw [he, Nat.add_comm, Nat.mul_comm (wordsNat m.val)])⟩

/-- An odd count of assembly limbs leaves the top half of the destination
untouched. Discard it, cancel the low limb, and divide by the missing radix. -/
theorem reduce_limb_spec (z m : Slice U64) (n0 : U32) (hz : z.length = m.length) (hk : 2 ≤ m.length)
    (hm : wordsNat m.val < 2 ^ (32 * (2 * m.length - 1)))
    (hn : (wordsNat m.val * n0.val + 1) % 2 ^ 32 = 0)
    (hlt : wordsNat z.val % 2 ^ (32 * (2 * m.length - 1)) < wordsNat m.val) :
    low.arm.mont.reduce_limb z m n0 ⦃ r =>
      r.length = m.length ∧ wordsNat r.val < wordsNat m.val ∧
      wordsNat r.val * 2 ^ 32 % wordsNat m.val =
        wordsNat z.val % 2 ^ (32 * (2 * m.length - 1)) % wordsNat m.val ⦄ := by
  unfold low.arm.mont.reduce_limb
  step as ⟨i, hi⟩
  step as ⟨w, hw⟩
  simp only [low_eq, lift, bind_ok]
  step as ⟨x, hx⟩
  have hxl : x.length = m.length := by rw [hx, Slice.set_length, hz]
  have hzl : z.val.length = m.length := hz
  have he : wordsNat x.val = wordsNat z.val % 2 ^ (32 * (2 * m.length - 1)) := by
    rw [hx, Slice.set_val_eq, hw, ← getElem!_pos, mask_last _ _ (by scalar_tac), hi, Slice.len_val,
      Nat.sub_add_cancel (by omega)]
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  let u := core.convert.num.FromU64U32.from (core.num.U32.wrapping_mul (UScalar.cast .U32 a) n0)
  have eu : u.val = a.val % 2 ^ 32 * n0.val % 2 ^ 32 := by
    simp only [u, core.convert.num.FromU64U32.from_val_eq, core.num.U32.wrapping_mul_val_eq,
      UScalar.cast_val_eq, UScalar.size, UScalarTy.numBits]
  have hu : u.val < 2 ^ 32 := by rw [eu]; omega
  step with reduce_word_spec a b u 0#u64 hu (by decide) as ⟨lo, hi', hl⟩
  have hxa : a = x.val[0]! := by rw [ha, ← getElem!_pos]
  have hmb : b = m.val[0]! := by rw [hb, ← getElem!_pos]
  rw [hxa] at eu
  change lo.val % 2 ^ 32 + 2 ^ 32 * hi'.val = a.val + u.val * b.val + 0 at hl
  rw [hxa, hmb, Nat.add_zero] at hl
  have inv : Inv x m u 1 x hi' := by
    refine ⟨le_rfl, by omega, hxl, fun _ _ => rfl, ?_⟩
    simpa [wordsNat_nil] using initial x.val m.val n0.val u.val lo.val hi'.val
      (by scalar_tac) (by scalar_tac) hn eu hl
  rw [← he] at hlt ⊢
  exact finish x m u hi' hxl hu inv hlt hm

end rind.armv7.mont
