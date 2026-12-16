module
public import Rind.X86_64.RsaExponents
public import Rind.Loop
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.rsa rind.Loop

/-!
# Word operations in RSA exponent derivation

Ascending loops overwrite one limb at a time. The suffix starting at the
cursor is still the original one, including both inputs to a right shift.
-/

namespace rind.x86_64.rsaGen
open rind.x86_64.rsa PrivKey mid.rsa_priv.exponents

abbrev value (s : Slice U64) := wordsNat s.val
abbrev limb (n i : Nat) := n / 2 ^ (64 * i) % W

theorem ltWidth (s : Slice U64) : value s < 2 ^ (64 * s.length) := wordsNat_lt' _

theorem read_limb {s : Slice U64} {i : Usize} {x : U64} {h : i.val < s.val.length}
    (hx : x = s.val[i.val]'h) : x.val = limb (value s) i.val := by
  rw [hx, ← getElem!_pos, word_val _ _ h]

theorem past_end {s : Slice U64} {j : Nat} (h : s.length ≤ j) : limb (value s) j = 0 := by
  have hlt := lt_of_lt_of_le (ltWidth s) (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 64 h))
  rw [limb, Nat.div_eq_of_lt hlt, Nat.zero_mod]

theorem take_step (x : Slice U64) (i : Usize) (v : U64) (hi : i.val < x.length) :
    wordsNat ((x.set i v).val.take (i.val + 1)) =
      wordsNat (x.val.take i.val) + 2 ^ (64 * i.val) * v.val := by
  rw [Slice.set_val_eq, wordsNat_take_succ _ _ (by simpa using hi),
    getElem!_set_self _ _ _ hi, List.take_set_of_le (le_refl _)]

/-- Partly written value at the cursor. -/
structure Writing (x : Slice U64) (n i : Nat) (y : Slice U64) : Prop where
  size : y.length = x.length
  low : wordsNat (y.val.take i) = n % 2 ^ (64 * i)
  high : ∀ j, i ≤ j → y.val[j]! = x.val[j]!

theorem Writing.init (x : Slice U64) (n : Nat) : Writing x n 0 x :=
  ⟨rfl, by simp [wordsNat_nil, Nat.mod_one], fun _ _ => rfl⟩

theorem Writing.done {x y : Slice U64} {n : Nat} (h : Writing x n x.length y)
    (hn : n < 2 ^ (64 * x.length)) : y.length = x.length ∧ value y = n := by
  have e := h.low
  rw [List.take_of_length_le h.size.le, Nat.mod_eq_of_lt hn] at e
  exact ⟨h.size, e⟩

theorem Writing.next {x y : Slice U64} {n : Nat} {i : Usize} (h : Writing x n i.val y)
    (hi : i.val < x.length) (v : U64) (hv : v.val = limb n i.val) :
    Writing x n (i.val + 1) (y.set i v) := by
  refine ⟨by simp [h.size], ?_, ?_⟩
  · rw [take_step _ _ _ (by rw [h.size]; exact hi), h.low, hv, Nat.mul_succ, pow_add]
    exact Nat.mod_mul.symm
  · intro j hj
    rw [Slice.set_val_eq, getElem!_set_ne _ _ _ _ (by omega), h.high _ (by omega)]

theorem Writing.read {x y : Slice U64} {n i j : Nat} (h : Writing x n i y)
    (hj : i ≤ j) (hlt : j < y.val.length) : y.val[j].val = limb (value x) j := by
  rw [← getElem!_pos, h.high _ hj, word_val _ _ (by rw [← Slice.length, ← h.size]; exact hlt)]

abbrev ones := 18446744073709551615#u64
def flags (a : Prop) [Decidable a] : U64 := if a then ones else 0#u64

theorem mux (a : Prop) [Decidable a] (u v : U64) :
    u ^^^ ((u ^^^ v) &&& flags a) = if a then v else u := by
  unfold flags
  split <;> apply UScalar.eq_of_val_eq
  · rw [UScalar.val_xor, and_keep _ _ 1 (by rfl) (by decide), one_mul, UScalar.val_xor,
      ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  · rw [UScalar.val_xor, and_keep _ _ 0 (by rfl) (by decide), zero_mul, Nat.xor_zero]

theorem mask_eq (bit : U64) (a : Prop) [Decidable a] (h : bit.val = if a then 1 else 0) :
    mask bit = ok (flags a) := by
  simp only [mask, posint_opaque_eq, lift, bind_ok, flags]
  split at h <;> rename_i ha
  · rw [show bit = 1#u64 from UScalar.eq_of_val_eq h, ite_eq_left ha]; rfl
  · rw [show bit = 0#u64 from UScalar.eq_of_val_eq h, ite_eq_right ha]; rfl

theorem borrow_spec (x y b : U64) (hb : b.val ≤ 1) :
    mid.rsa_priv.exponents.sub_borrow x y b ⦃ d o => o.val ≤ 1 ∧
      (x.val : Int) - y.val - b.val = d.val - 2 ^ 64 * o.val ⦄ :=
  posint_sub_borrow_spec x y b hb

-- The same iterator split occurs in each translated for-loop.
macro "rsa_next " it:ident n:term:max hn:ident hi:ident hstep:ident heq:ident : tactic =>
  `(tactic| (
    step as ⟨op, it', hop, hend⟩
    cases op
    case' none =>
      have $heq : ($it).start.val = $n := by split at hop <;> simp at hop <;> omega
      simp only [WP.spec_ok]
    case' some i =>
      have hlt : ($it).start.val < ($it).end.val := by by_contra hc; simp [hc] at hop
      simp only [hlt, ite_true, Option.some.injEq] at hop
      obtain ⟨hi, $hstep⟩ := hop
      subst i
      have $hn : it'.end.val = $n := by rw [hend]; assumption
      have $hi : ($it).start.val < $n := by omega
      skip
    rotate_left ))

theorem select_spec (x y : Slice U64) (a : Prop) [Decidable a] (hy : y.length = x.length) :
    select x y (flags a) ⦃ z => z.length = x.length ∧ value z = if a then value y else value x ⦄ := by
  let n := if a then value y else value x
  have hn : n < 2 ^ (64 * x.length) := by
    unfold n; split
    · rw [← hy]; exact ltWidth _
    · exact ltWidth _
  unfold select select_loop
  apply WP.spec_mono (range_loop x.length (Writing x n) _ ?_ ⟨0#usize, x.len⟩ x rfl (by simp) (Writing.init x n))
  · exact fun _ h => h.done hn
  intro it z he hs h
  simp only [select_loop.body]
  rsa_next it x.length hnext hlt hstep heq
  · rw [heq] at h; exact h
  · have hz := h.size
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    simp only [lift, bind_ok, mux]
    step as ⟨o, ho⟩
    rw [ho, hstep]
    refine ⟨hnext, rfl, hlt, h.next hlt _ ?_⟩
    rw [hu, hv]
    unfold n
    split
    · rw [← getElem!_pos, word_val _ _ (by rw [← Slice.length, hy]; exact hlt)]
    · exact h.read (le_refl _) (by unfold Slice.length at *; omega)

private theorem limb_or (u v i : Nat) : limb (u ||| v) i = limb u i ||| limb v i := by
  simp only [limb, W, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_or_distrib]
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_or, Bool.and_or_distrib_left]

theorem join_spec (x y : Slice U64) (hy : y.length = x.length) :
    divide_by_gcd_loop1 ⟨0#usize, x.len⟩ x y ⦃ z =>
      z.length = x.length ∧ value z = value x ||| value y ⦄ := by
  let n := value x ||| value y
  have hn : n < 2 ^ (64 * x.length) := Nat.or_lt_two_pow (ltWidth x) (hy ▸ ltWidth y)
  unfold divide_by_gcd_loop1
  apply WP.spec_mono (range_loop x.length (Writing x n) _ ?_ ⟨0#usize, x.len⟩ x rfl (by simp) (Writing.init x n))
  · exact fun _ h => h.done hn
  intro it z he hs h
  simp only [divide_by_gcd_loop1.body]
  rsa_next it x.length hnext hlt hstep heq
  · rw [heq] at h; exact h
  · have hz := h.size
    step as ⟨v, hv⟩
    step as ⟨u, hu⟩
    simp only [lift, bind_ok]
    step as ⟨o, ho⟩
    rw [ho, hstep]
    refine ⟨hnext, rfl, hlt, h.next hlt _ ?_⟩
    rw [UScalar.val_or, hu, h.read (le_refl _), hv, ← getElem!_pos, word_val _ _ (by rw [← Slice.length, hy]; exact hlt), limb_or]

/-- Two adjacent words supply all the bits of a shifted word. -/
theorem shifted (n j b : Nat) (hb : b < 64) :
    (limb n j >>> b) ||| ((limb n (j+1) <<< (64-b)) % W) =
      n / 2 ^ (64*j + b) % W := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [limb, W, ← Nat.shiftRight_eq_div_pow, Nat.testBit_or, Nat.testBit_shiftRight,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  by_cases h : k < 64
  · by_cases h' : b + k < 64
    · simp [h, h', show ¬ k ≥ 64 - b by omega, Nat.add_assoc]
    · simp [h, h', show k ≥ 64 - b by omega, show k - (64 - b) < 64 by omega,
        show 64 * (j + 1) + (k - (64 - b)) = 64 * j + b + k by omega]
  · simp [h, show ¬ b + k < 64 by omega]

theorem read_or_zero {x z : Slice U64} {n i : Nat} (h : Writing x n i z)
    (j len : Usize) (hj : i ≤ j.val) (hl : len.val = x.length) :
    (if j < len then z.index_usize j else ok 0#u64) ⦃ v => v.val = limb (value x) j.val ⦄ := by
  have hz := h.size
  split
  · step as ⟨v, hv⟩
    rw [hv, h.read hj]
  · simp only [WP.spec_ok, past_end (s := x) (j := j.val) (by scalar_tac)]; rfl

set_option maxHeartbeats 500000 in
theorem half_spec (x : Slice U64) (a : Prop) [Decidable a] (_hl : x.length ≤ 64) :
    shift_right_1 x (flags a) ⦃ z => z.length = x.length ∧ value z = if a then value x / 2 else value x ⦄ := by
  let n := if a then value x / 2 else value x
  have hn : n < 2 ^ (64 * x.length) := by have := ltWidth x; unfold n; split <;> omega
  unfold shift_right_1 shift_right_1_loop
  apply WP.spec_mono (range_loop x.length (Writing x n) _ ?_ ⟨0#usize, x.len⟩ x rfl (by simp) (Writing.init x n))
  · exact fun _ h => h.done hn
  intro it z he hs h
  simp only [shift_right_1_loop.body]
  rsa_next it x.length hnext hlt hstep heq
  · rw [heq] at h; exact h
  · have hz := h.size
    step as ⟨j, hj⟩
    step with read_or_zero h j x.len (by omega) rfl as ⟨v, hv⟩
    step as ⟨u, hu⟩
    step as ⟨lo, hlo⟩
    step as ⟨hi, hhi⟩
    simp only [lift, bind_ok, mux]
    step as ⟨o, ho⟩
    rw [ho, hstep]
    refine ⟨hnext, rfl, hlt, h.next hlt _ ?_⟩
    have hu' : u.val = limb (value x) it.start.val := by rw [hu, h.read (le_refl _)]
    unfold n
    split
    · rw [UScalar.val_or, hlo, hhi, hu', hv, hj]
      conv => rhs; unfold limb; rw [Nat.div_div_eq_div_mul, Nat.mul_comm 2, ← pow_succ]
      rw [size_u64]
      exact shifted (value x) it.start.val 1 (by decide)
    · exact hu'

theorem shift_pass (x : Slice U64) (len w : Usize) (bits : I32) (a : Prop) [Decidable a]
    (hl : len.val = x.length) (hx : x.length ≤ 64) (hw : w.val ≤ 64)
    (hb : 0 ≤ bits.val ∧ bits.val < 64) :
    shift_right_secret_loop0_loop0 ⟨0#usize, len⟩ x len (flags a) w bits ⦃ z =>
      z.length = x.length ∧ value z = if a then value x / 2 ^ (64 * w.val + bits.val.toNat) else value x ⦄ := by
  let n := if a then value x / 2 ^ (64 * w.val + bits.val.toNat) else value x
  have hn : n < 2 ^ (64 * x.length) := by
    have := ltWidth x
    unfold n; split
    · exact lt_of_le_of_lt (Nat.div_le_self _ _) this
    · exact this
  unfold shift_right_secret_loop0_loop0
  apply WP.spec_mono (range_loop x.length (Writing x n) _ ?_ ⟨0#usize, len⟩ x hl (by simp) (Writing.init x n))
  · exact fun _ h => h.done hn
  intro it z he hs h
  simp only [shift_right_secret_loop0_loop0.body]
  rsa_next it x.length hnext hlt hstep heq
  · rw [heq] at h; exact h
  · have hz := h.size
    step as ⟨j, hj⟩
    step with read_or_zero h j len (by omega) hl as ⟨lo, hlo⟩
    step as ⟨k, hk⟩
    apply WP.spec_bind (Pₘ := fun hi : U64 => hi.val = limb (value x) (j.val + 1))
    · split
      · step as ⟨k', hk'⟩
        step as ⟨v, hv⟩
        rw [hv, h.read (by omega), hk']
      · simp only [WP.spec_ok, past_end (s := x) (j := j.val + 1) (by scalar_tac)]; rfl
    intro hi hhi
    apply WP.spec_bind (Pₘ := fun v : U64 => v.val = value x / 2 ^ (64 * j.val + bits.val.toNat) % W)
    · split
      · rw [WP.spec_ok]; exact hlo
      · rename_i hne
        have hp : bits.val ≠ 0 := by intro e; apply hne; exact IScalar.eq_of_val_eq e
        step as ⟨l, hl'⟩
        step as ⟨r, hr⟩
        step as ⟨u, hu⟩
        rw [UScalar.val_or, hl', hu, hlo, hhi, hr, show (64 - bits.val).toNat = 64 - bits.val.toNat by omega]
        rw [size_u64]
        exact shifted (value x) j.val bits.val.toNat (by omega)
    intro v hv
    step as ⟨u, hu⟩
    simp only [lift, bind_ok, mux]
    step as ⟨o, ho⟩
    rw [ho, hstep]
    refine ⟨hnext, rfl, hlt, h.next hlt _ ?_⟩
    unfold n
    split
    · rw [hv, limb, Nat.div_div_eq_div_mul, ← pow_add, hj]
      congr 3; ring
    · rw [hu, h.read (le_refl _)]

set_option maxHeartbeats 500000 in
theorem secret_spec (x : Slice U64) (s : Usize) (out : Slice U64) (ho : out.length = x.length)
    (hx : x.length ≤ 64) (hs : s.val < 64 * x.length) :
    shift_right_secret x s out ⦃ z => z.length = x.length ∧ value z = value x / 2 ^ s.val ⦄ := by
  unfold shift_right_secret
  step as ⟨z, hz⟩
  subst z
  unfold shift_right_secret_loop0
  apply loop.spec_decr_nat (fun st => 12 - st.2.val.toNat)
    (fun st : Slice U64 × I32 => 0 ≤ st.2.val ∧ st.2.val ≤ 12 ∧ st.1.length = x.length ∧
      value st.1 = value x / 2 ^ (s.val % 2 ^ st.2.val.toNat))
  · rintro ⟨y, bit⟩ ⟨hb, hb', hy, hv⟩
    simp only at hb hb' hy hv
    have hlim : 2 ^ bit.val.toNat ≤ 4096 := Nat.pow_le_pow_right (n := 2) (by decide) (show bit.val.toNat ≤ 12 by omega)
    unfold shift_right_secret_loop0.body
    step as ⟨d, hd⟩
    · rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
    have hd' : d.val = 2 ^ bit.val.toNat := by
      rw [hd, Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt]
      scalar_tac
    step as ⟨len, hlen⟩
    split
    · rename_i hlt
      have hb12 : bit.val.toNat < 12 := by
        by_contra h
        rw [show bit.val.toNat = 12 by omega] at hd'
        scalar_tac
      step as ⟨sh, hsh⟩
      · rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
      let bitOn := s.val / 2 ^ bit.val.toNat % 2 = 1
      have hm : (UScalar.cast .U64 (sh &&& 1#usize)).val = if bitOn then 1 else 0 := by
        rw [UScalar.cast_val_eq, UScalar.val_and, show (1#usize).val = 1 by rfl, Nat.and_one_is_mod,
          hsh, Nat.shiftRight_eq_div_pow]
        unfold bitOn
        split <;> scalar_tac
      simp only [lift, bind_ok, mask_eq _ bitOn hm]
      step as ⟨w, hw⟩
      step as ⟨t, ht⟩
      have ht' : t.val = (d.val : Int) := by
        rw [ht, Int.shiftLeft_eq, one_mul, hd']
        simp only [Int.natCast_pow, Int.cast_ofNat_Int]
        have hi : (2 : Int) ^ bit.val.toNat ≤ 4096 := by exact_mod_cast hlim
        have hj : 0 < (2 : Int) ^ bit.val.toNat := by positivity
        apply Int.bmod_eq_of_le <;> norm_num [I32.size, I32.numBits, IScalarTy.numBits] <;> omega
      step as ⟨b, hbv⟩
      have hbit : b.val = (d.val : Int) % 64 := by rw [hbv, ht', Int.tmod_eq_emod_of_nonneg (by omega)]
      step with shift_pass y x.len w b bitOn (by simp [hy]) (by omega) (by omega) (by omega)
        as ⟨z, hzl, hzv⟩
      step as ⟨b', hb'v⟩
      refine ⟨by omega, by omega, hzl.trans hy, ?_, by omega⟩
      have hoff : 64 * w.val + b.val.toNat = d.val := by omega
      rw [hzv, hv, hoff, hd', show b'.val.toNat = bit.val.toNat + 1 by omega,
        pow_succ 2 bit.val.toNat, Nat.mod_mul]
      split
      · rename_i e
        rw [e, Nat.mul_one, pow_add, Nat.div_div_eq_div_mul]
      · rename_i e
        rw [show s.val / 2 ^ bit.val.toNat % 2 = 0 by omega, Nat.mul_zero, Nat.add_zero]
    · have he : s.val % 2 ^ bit.val.toNat = s.val := Nat.mod_eq_of_lt (by scalar_tac)
      rw [he] at hv
      exact (WP.spec_ok _).mpr ⟨hy, hv⟩
  · simp [Nat.mod_one]
private structure Diff (x y : Slice U64) (c i : Nat) (z : Slice U64) (b : U64) : Prop where
  size : z.length = x.length
  bit : b.val ≤ 1
  eqn : wordsNat (x.val.take i) + 2 ^ (64*i) * b.val =
    c * wordsNat (y.val.take i) + wordsNat (z.val.take i)

private theorem Diff.init (x y : Slice U64) (c : Nat) (z : Slice U64) (h : z.length = x.length) :
    Diff x y c 0 z 0#u64 := ⟨h, by decide, by simp [wordsNat_nil]⟩

private theorem Diff.next {x y z : Slice U64} {c : Nat} {i : Usize} {b : U64}
    (h : Diff x y c i.val z b) (hi : i.val < x.length) (hy : y.length = x.length)
    (d b' : U64) (hb : b'.val ≤ 1)
    (hd : (x.val[i.val]!.val : Int) - ↑(c * y.val[i.val]!.val) - b.val = d.val - 2 ^ 64 * b'.val) :
    Diff x y c (i.val + 1) (z.set i d) b' := by
  refine ⟨by simp [h.size], hb, ?_⟩
  have he : x.val[i.val]!.val + 2 ^ 64 * b'.val = c * y.val[i.val]!.val + b.val + d.val := by omega
  rw [take_step _ _ _ (by rw [h.size]; exact hi), wordsNat_take_succ _ _ hi,
    wordsNat_take_succ _ _ (show i.val < y.length by omega), Nat.mul_succ, pow_add]
  calc
    _ = wordsNat (x.val.take i.val) + 2 ^ (64*i.val) * (x.val[i.val]!.val + 2 ^ 64 * b'.val) := by ring
    _ = wordsNat (x.val.take i.val) + 2 ^ (64*i.val) * b.val +
        2 ^ (64*i.val) * (c * y.val[i.val]!.val + d.val) := by rw [he]; ring
    _ = _ := by rw [h.eqn]; ring

private theorem Diff.done {x y z : Slice U64} {c : Nat} {b : U64}
    (h : Diff x y c x.length z b) (hy : y.length = x.length) :
    z.length = x.length ∧ b.val = (if value x < c * value y then 1 else 0) ∧
      (c * value y ≤ value x → value z = value x - c * value y) := by
  have he := h.eqn
  rw [List.take_length, List.take_of_length_le hy.le, List.take_of_length_le h.size.le] at he
  have hz := ltWidth z
  rw [h.size] at hz
  have hbit := h.bit
  change value x + _ * b.val = c * value y + value z at he
  refine ⟨h.size, ?_⟩
  rcases (show b.val = 0 ∨ b.val = 1 by omega) with h0 | h0 <;>
    simp only [h0, mul_zero, mul_one] at he ⊢ <;> split <;> omega

theorem minus_spec (z x y : Slice U64) (hz : z.length = x.length) (hy : y.length = x.length) :
    sub z x y ⦃ b o => o.length = x.length ∧ b.val = (if value x < value y then 1 else 0) ∧
      (value y ≤ value x → value o = value x - value y) ⦄ := by
  unfold sub sub_loop
  apply range_loop' x.length (fun i (st : Slice U64 × U64) => Diff x y 1 i st.1 st.2) _
    _ _ ⟨0#usize, z.len⟩ (z, 0#u64) hz (by simp) (Diff.init _ _ _ _ hz)
  rintro it ⟨o,b⟩ he hs h
  simp only at h
  simp only [sub_loop.body]
  rsa_next it x.length hnext hlt hstep heq
  · rw [heq] at h
    simpa using h.done hy
  · have hol := h.size
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    step with borrow_spec u v b h.bit as ⟨d, b', hb, hd⟩
    step as ⟨o', ho⟩
    rw [ho, hstep]
    refine ⟨hnext, rfl, hlt, h.next hlt hy d b' hb ?_⟩
    rw [hu, hv, ← getElem!_pos, ← getElem!_pos] at hd
    simpa only [one_mul] using hd

theorem masked_spec (x y : Slice U64) (a : Prop) [Decidable a] (hy : y.length = x.length)
    (hle : (if a then 1 else 0) * value y ≤ value x) :
    sub_masked x y (flags a) ⦃ z => z.length = x.length ∧ value z = value x - (if a then 1 else 0) * value y ⦄ := by
  let c := if a then 1 else 0
  have hc : c ≤ 1 := by unfold c; split <;> decide
  unfold sub_masked sub_masked_loop
  apply range_loop' x.length (fun i (st : Slice U64 × U64) => Diff x y c i st.1 st.2 ∧
      ∀ j, i ≤ j → st.1.val[j]! = x.val[j]!) _
    _ _ ⟨0#usize, x.len⟩ (x, 0#u64) rfl (by simp) ⟨Diff.init _ _ _ _ rfl, fun _ _ => rfl⟩
  rintro it ⟨o,b⟩ he hs ⟨h,hh⟩
  simp only at h hh
  simp only [sub_masked_loop.body]
  rsa_next it x.length hnext hlt hstep heq
  · rw [heq] at h
    exact ⟨h.size, (h.done hy).2.2 hle⟩
  · have hol := h.size
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    simp only [lift, bind_ok]
    step with borrow_spec u (v &&& flags a) b h.bit as ⟨d, b', hb, hd⟩
    step as ⟨o', ho⟩
    rw [ho, hstep]
    refine ⟨hnext, rfl, hlt, h.next hlt hy d b' hb ?_, ?_⟩
    · have hv' := and_keep v (flags a) c (by unfold c flags; split <;> rfl) hc
      rw [hv', hu, ← getElem!_pos, hh _ (le_refl _), hv, ← getElem!_pos] at hd
      exact hd
    · intro j hj
      rw [Slice.set_val_eq, getElem!_set_ne _ _ _ _ (by omega), hh _ (by omega)]

end rind.x86_64.rsaGen
