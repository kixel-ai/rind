module
public import Rind.X86_64.RsaLimbs
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.rsa rind.Loop

/-!
# Deriving the cofactor of the RSA prime difference

Relate the remaining binary GCD iterations to the two current registers.
For the subsequent division, the low bits of the quotient have already
been written and the residual dividend is still an exact multiple.
-/

namespace rind.x86_64.rsaGen
open rind.x86_64.rsa PrivKey mid.rsa_priv.exponents

private theorem put_bit (x : Slice U64) (i : Nat) (h : value x < 2 ^ i)
    (j : Usize) (hj : j.val = i / 64) (hl : j.val < x.length)
    (b : Nat) (hb : b ≤ 1) (w : U64) (hw : w.val = b <<< (i % 64) % W)
    (lo : U64) (hlo : lo = x.val[j.val]'hl) :
    value (x.set j (lo ||| w)) = value x + 2 ^ i * b := by
  have he : 64 * j.val + i % 64 = i := by omega
  have hlt : lo.val < 2 ^ (i % 64) := by
    rw [hlo, ← getElem!_pos, word_val _ _ hl]
    apply lt_of_le_of_lt (Nat.mod_le _ _)
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_comm, he]
    exact h
  have hw' : b * 2 ^ (i % 64) < W := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ hb)
    rw [one_mul]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hwv : (lo ||| w).val = b * 2 ^ (i % 64) + lo.val := by
    rw [UScalar.val_or, hw, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hw', Nat.or_comm,
      ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hlt, Nat.shiftLeft_eq]
  have H := wordsNat_set x.val j.val (lo ||| w) hl
  rw [hwv, ← hlo, add_mul, mul_assoc, ← pow_add, Nat.add_comm (i % 64), he] at H
  unfold value
  rw [Slice.set_val_eq, mul_comm (2 ^ i)]
  omega

theorem odd_spec (x g out : Slice U64) (hx : 0 < x.length) (hx' : x.length ≤ 64)
    (hg : g.length = x.length) (ho : out.length = x.length) (hodd : value g % 2 = 1)
    (q : Nat) (hq : q < 2 ^ (64 * x.length)) (he : value x = value g * q) :
    divide_exact_odd x g out ⦃ _ z => z.length = x.length ∧
      value z = exactOdd (64 * x.length) (value x) (value g) ⦄ := by
  rw [he, exactOdd_spec _ _ _ hodd hq]
  unfold divide_exact_odd
  step as ⟨o, hol, hov⟩
  step as ⟨n, hn⟩
  have hn' : n.val = 64 * x.length := by scalar_tac
  unfold divide_exact_odd_loop
  apply range_loop' n.val (fun i (st : Slice U64 × Slice U64) =>
    st.1.length = x.length ∧ st.2.length = x.length ∧ value st.2 < 2 ^ i ∧
    ∃ t, value st.1 = value g * t ∧ q = value st.2 + 2 ^ i * t)
    _ _ _ ⟨0#usize,n⟩ (x,o) rfl (by simp) ?_
  · rintro it ⟨y,z⟩ hend hs ⟨hy,hz,hlo,t,ht,hq'⟩
    simp only at hy hz hlo ht hq'
    simp only [divide_exact_odd_loop.body]
    rsa_next it n.val hnext hlt hstep heq
    · rw [heq, hn'] at hq'
      have ht0 : t = 0 := by
        by_contra h
        have := Nat.mul_le_mul_left (2 ^ (64 * x.length)) (show 1 ≤ t by omega)
        omega
      rw [ht0, mul_zero, Nat.add_zero] at hq'
      exact ⟨hz, hq'.symm⟩
    · step as ⟨u, hu⟩
      have hbit : (u &&& 1#u64).val = t % 2 := by
        rw [UScalar.val_and, show (1#u64).val = 1 by rfl, Nat.and_one_is_mod, hu,
          ← wordsNat_mod_two y.val (show 0 < y.length by omega)]
        change value y % 2 = _
        rw [ht, Nat.mul_mod, hodd]; simp
      have hf : (if t % 2 = 1 then 1 else 0) = t % 2 := by split <;> omega
      simp only [lift, bind_ok, mask_eq _ (t % 2 = 1) (hbit.trans hf.symm)]
      step with masked_spec y g (t % 2 = 1) (by omega) (by
        rw [hf, ht, mul_comm]; exact Nat.mul_le_mul_left _ (Nat.mod_le _ _)) as ⟨y', hy', hv'⟩
      have hmax : core.num.U64.MAX = flags True := by decide +kernel
      rw [hmax]
      step with half_spec y' True (by omega) as ⟨y'', hy'', hv''⟩
      step as ⟨r, hr⟩
      step as ⟨v, hv⟩
      step as ⟨j, hj⟩
      step as ⟨lo, hlow⟩
      step as ⟨o', ho'⟩
      have hput : value o' = value z + 2 ^ it.start.val * (t % 2) := by
        rw [ho']
        refine put_bit z it.start.val hlo j hj (by omega) (t % 2) (by omega) v ?_ lo hlow
        rw [hv, hbit, hr, size_u64]
      have hval : value y'' = value g * (t / 2) := by
        rw [hv'', ite_eq_left trivial, hv', ht, hf, Nat.mul_comm (t % 2), ← Nat.mul_sub,
          show t - t % 2 = 2 * (t / 2) by omega, ← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc,
          Nat.mul_div_cancel_left _ (by decide)]
      rw [hstep]
      refine ⟨hnext, rfl, hlt, by omega, by simp [ho', hz], ?_, t / 2, hval, ?_⟩
      · rw [hput, pow_succ]
        have := Nat.mul_le_mul_left (2 ^ it.start.val) (show t % 2 ≤ 1 by omega)
        omega
      · rw [hput, pow_succ, Nat.add_assoc, Nat.mul_assoc, ← Nat.mul_add, Nat.mod_add_div, ← hq']
  · have hzero : value o = 0 := by rw [value, hov, wordsNat_replicate_zero]
    exact ⟨rfl, hol.trans ho, by simp [hzero], q, he, by simp [hzero]⟩

private def scale (s : Nat) (r : Nat × Nat) := (2 ^ s * r.1, r.2)
private def both (u v : Nat) := u % 2 = 1 ∧ v % 2 = 1
private instance (u v : Nat) : Decidable (both u v) := by unfold both; infer_instance

private theorem round (k s u v u' v' : Nat)
    (hu : u' = if both u v ∧ ¬ u < v then u - v else u)
    (hv : v' = if both u v ∧ u < v then v - u else v) :
    scale (s + if u' % 2 = 0 ∧ v' % 2 = 0 then 1 else 0)
      (binary k (if u' % 2 = 0 then u' / 2 else u') (if v' % 2 = 0 then v' / 2 else v')) =
    scale s (binary (k+1) u v) := by
  subst u' v'
  rw [binary]
  by_cases h : u % 2 = 0
  · have h' : ¬ both u v := fun hh => by have := hh.1; omega
    by_cases j : v % 2 = 0 <;> simp [h, h', j, scale, pow_succ, mul_assoc]
  by_cases j : v % 2 = 0
  · have h' : ¬ both u v := fun hh => by have := hh.2; omega
    simp [h, h', j]
  have h' : both u v := ⟨by omega, by omega⟩
  by_cases l : u < v
  · simp [h, j, l, h', show (v-u)%2 = 0 by omega]
  · simp [h, j, l, h', show (u-v)%2 = 0 by omega]

private theorem flags_and (a b : Prop) [Decidable a] [Decidable b] :
    flags a &&& flags b = flags (a ∧ b) := by
  by_cases ha : a <;> by_cases hb : b <;> simp only [flags, ha, hb, and_true, and_false, ↓reduceIte] <;> rfl

private theorem flags_not (a : Prop) [Decidable a] : ~~~ flags a = flags (¬ a) := by
  by_cases ha : a <;> simp only [flags, ha, ↓reduceIte, not_true_eq_false, not_false_eq_true] <;> rfl

private theorem odd_pair (u v : Slice U64) (hu : 0 < u.val.length) (hv : 0 < v.val.length) :
    ((u.val[0] &&& v.val[0]) &&& 1#u64).val = if both (value u) (value v) then 1 else 0 := by
  rw [show u.val[0] &&& v.val[0] &&& 1#u64 = (u.val[0] &&& 1#u64) &&& (v.val[0] &&& 1#u64) by
    apply UScalar.eq_of_val_eq
    simp only [UScalar.val_and]
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [Nat.testBit_and]
    cases (1#u64).val.testBit j <;> simp]
  unfold both value
  apply word_and_ite <;>
    rw [UScalar.val_and, show (1#u64).val = 1 by rfl, Nat.and_one_is_mod, wordsNat_mod_two _ (by assumption)] <;>
    split <;> omega

private theorem even_bit (u : Slice U64) (hu : 0 < u.val.length) :
    (~~~u.val[0] &&& 1#u64).val = if value u % 2 = 0 then 1 else 0 := by
  rw [UScalar.val_and, show (1#u64).val = 1 by rfl, Nat.and_one_is_mod, not_val, value, wordsNat_mod_two _ hu]
  have h : u.val[0].val < 2 ^ 64 := by have := u.val[0].hBounds; simpa using this
  split <;> omega

private theorem increment (s : Usize) (hs : s.val ≤ 8192) (a b : Prop) [Decidable a] [Decidable b] :
    (core.num.Usize.wrapping_add s (UScalar.cast .Usize ((flags a &&& flags b) &&& 1#u64))).val =
      s.val + if a ∧ b then 1 else 0 := by
  rw [flags_and, core.num.Usize.wrapping_add_val_eq, UScalar.cast_val_eq, UScalar.val_and]
  unfold flags
  split <;> simp only [show ones.val = 18446744073709551615 by rfl,
    show (1#u64).val = 1 by rfl, show (0#u64).val = 0 by rfl, Nat.and_one_is_mod, UScalar.size, UScalarTy.numBits] <;>
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega

set_option maxHeartbeats 600000 in
private theorem gcd_loop (n : Usize) (x y t : Slice U64) (hn : n.val ≤ 8192)
    (hx : 0 < x.length) (hx' : x.length ≤ 64) (hy : y.length = x.length) (ht : t.length = x.length) :
    divide_by_gcd_loop0 ⟨0#usize,n⟩ x y t 0#usize ⦃ u v z s =>
      u.length = x.length ∧ v.length = x.length ∧ z.length = x.length ∧
      (2 ^ s.val, value u ||| value v) = binary n.val (value x) (value y) ⦄ := by
  unfold divide_by_gcd_loop0
  apply range_loop' n.val (fun i (st : Slice U64 × Slice U64 × Slice U64 × Usize) =>
      st.1.length = x.length ∧ st.2.1.length = x.length ∧ st.2.2.1.length = x.length ∧
      st.2.2.2.val ≤ i ∧ scale st.2.2.2.val (binary (n.val-i) (value st.1) (value st.2.1)) =
        binary n.val (value x) (value y)) _ _ _ ⟨0#usize,n⟩ (x,y,t,0#usize) rfl (by simp) ?_
  · rintro it ⟨u,v,z,s⟩ he hs ⟨hu,hv,hz,hsv,hi⟩
    simp only at hu hv hz hsv hi
    simp only [divide_by_gcd_loop0.body]
    rsa_next it n.val hnext hlt hstep heq
    · rw [heq, Nat.sub_self, binary, scale, mul_one] at hi
      exact ⟨hu,hv,hz,hi⟩
    · let a := both (value u) (value v)
      let b := value u < value v
      step as ⟨u0, hu0⟩
      step as ⟨v0, hv0⟩
      rw [hu0, hv0]
      simp only [lift, bind_ok, mask_eq _ a (odd_pair u v (by change 0 < u.length; omega) (by change 0 < v.length; omega))]
      step with minus_spec z u v (by omega) (by omega) as ⟨br, z1, hz1, hbr, hd⟩
      rw [mask_eq br b hbr]
      simp only [bind_ok, flags_not, flags_and]
      step with select_spec u z1 (a ∧ ¬ b) hz1 as ⟨u1, hu1, hue⟩
      step with minus_spec z1 v u1 (by omega) (by omega) as ⟨_, z2, hz2, _, hd'⟩
      step with select_spec v z2 (a ∧ b) hz2 as ⟨v1, hv1, hve⟩
      have hu' : value u1 = if a ∧ ¬ b then value u - value v else value u := by
        rw [hue]; split
        · rename_i h; exact hd (le_of_not_gt h.2)
        · rfl
      have hv' : value v1 = if a ∧ b then value v - value u else value v := by
        rw [hve]; split
        · rename_i h
          have hu'' : value u1 = value u := by rw [hu', ite_eq_right (fun h' => h'.2 h.2)]
          rw [hd' (hu'' ▸ le_of_lt h.2), hu'']
        · rfl
      step as ⟨i, hi0⟩
      let eu := value u1 % 2 = 0
      simp only [hi0, mask_eq _ eu (even_bit u1 (by change 0 < u1.length; omega)), bind_ok]
      step as ⟨j, hj0⟩
      let ev := value v1 % 2 = 0
      simp only [hj0, mask_eq _ ev (even_bit v1 (by change 0 < v1.length; omega)), bind_ok]
      step with half_spec u1 eu (by omega) as ⟨u2, hu2, huf⟩
      step with half_spec v1 ev (by omega) as ⟨v2, hv2, hvf⟩
      rw [hstep, increment s (by omega)]
      refine ⟨hnext, rfl, hlt, by omega, by omega, by omega, by split <;> omega, ?_⟩
      rw [huf, hvf, round _ _ _ _ _ _ hu' hv', show n.val - (it.start.val + 1) + 1 = n.val - it.start.val by omega]
      exact hi
  · refine ⟨rfl, hy, ht, by simp, ?_⟩
    simp [scale]

theorem gcd_spec (x y out : Slice U64) (hx : 0 < x.length) (hx' : x.length ≤ 64)
    (hy : y.length = x.length) (ho : out.length = x.length) (hp : 0 < value x) :
    divide_by_gcd x y out ⦃ o => o.length = x.length ∧
      value o = cofactor (64 * x.length) (value x) (value y) ⦄ := by
  unfold divide_by_gcd
  simp only [Scratch.Insts.CoreDefaultDefault.default, bind_ok]
  step as ⟨u, _, _, hu, _⟩
  step as ⟨v, _, _, hv, _⟩
  step as ⟨t, _, _, ht, _⟩
  step as ⟨u', hu'⟩
  step as ⟨v', hv'⟩
  step as ⟨n, hn⟩
  subst u' v'
  have hnv : n.val = 2 * (64 * x.length) := by scalar_tac
  step with gcd_loop n x y t (by omega) hx hx' hy ht as ⟨a,b,c,s,ha,hb,hc,hs⟩
  have hj := join_spec a b (by omega)
  rw [show a.len = x.len from UScalar.eq_of_val_eq ha] at hj
  step with hj as ⟨g,hg,hgv⟩
  rw [← hgv, hnv] at hs
  have hxw := ltWidth x
  have hyw := ltWidth y
  rw [hy] at hyw
  obtain ⟨he,hodd⟩ := binary_spec (2 * (64 * x.length)) (value x) (value y)
    (by have := Nat.size_le.mpr hxw; have := Nat.size_le.mpr hyw; omega) (by omega)
  rw [← hs] at he hodd
  simp only at he hodd
  have hdiv := Nat.gcd_dvd_left (value x) (value y)
  have hshift : s.val < 64 * x.length := by
    have hd := Nat.le_of_dvd hp hdiv
    rw [← he] at hd
    have ha' : 2 ^ s.val ≤ 2 ^ s.val * value g := Nat.le_mul_of_pos_right _ (by omega)
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  step with secret_spec x s c hc hx' hshift as ⟨z,hz,hzv⟩
  let q := value x / Nat.gcd (value x) (value y)
  have hq : q < 2 ^ (64 * z.length) := by rw [hz]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hxw
  have hqv : value z = value g * q := by
    rw [hzv, ← Nat.mul_div_cancel_left (value g * q) (Nat.two_pow_pos s.val), ← Nat.mul_assoc,
      he, Nat.mul_div_cancel' hdiv]
  step with odd_spec z g out (by omega) (by omega) (by omega) (by omega) hodd q hq hqv as ⟨_,o,hol,hov⟩
  rw [cofactor, ← hs, hov, hz, hzv]
  exact ⟨hol.trans hz, rfl⟩

end rind.x86_64.rsaGen
