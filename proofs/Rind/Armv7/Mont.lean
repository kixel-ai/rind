module
public import Rind.Armv7.Generated.RsaMont
public import Rind.Armv7.MontReduce
public import Rind.Armv7.RsaMont
public import Rind.HolInverseMod
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.rsa rind.armv7.rsa

/-!
# RSA Montgomery products on armv7

The two imported subroutines read the first `4 * num` bytes of each
operand and the low word of `n0`. Rust supplies aligned, nonwrapping slices
and an exclusive destination. The AAPCS call supplies a valid A32 or T32
return address, aligned SP and two stack arguments. As with the other
assembly calls we rely on sufficient stack, disjoint from code and data.
The respective frame bounds below SP are `4 * num + 52` and `16 * num + 288`.

Each file's SUBROUTINE_SAFE theorem bounds the trace by public addresses
and limb count alone. Rust selects a routine by CPU and width, including
whether the last half-word is padding. No primality or public value of
either factor is needed. The extra reduction traverses that same width.
-/

namespace rind.armv7.mont

theorem readLimbs_eq (v : List U64) (num : Nat) :
    readLimbs v num = wordsNat v % 2 ^ (32 * num) := by
  unfold readLimbs
  congr 1
  induction v with
  | nil => rfl
  | cons w v ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, Nat.ofDigits_cons, wordsNat_cons, ih]
    omega

/-- The buffers span the call and the low word of the inverse cancels
the modulus's low limb. -/
def Inputs (z x y m : Slice U64) (n0 : U64) (num : Nat) : Prop :=
  num ≤ 2 * z.length ∧ num ≤ 2 * x.length ∧ num ≤ 2 * y.length ∧ num ≤ 2 * m.length ∧
  (readLimbs m.val num * (n0.val % 2 ^ 32) + 1) % 2 ^ 32 = 0

/-- The subroutine postcondition constrains only the prefix written. -/
def Output (z x y m : Slice U64) (num : Nat) (r : Slice U64) : Prop :=
  let a := readLimbs x.val num
  let b := readLimbs y.val num
  let n := readLimbs m.val num
  r.length = z.length ∧ (a * b ≤ 2 ^ (32 * num) * n →
    readLimbs r.val num = holInverseMod n (2 ^ (32 * num)) * (a * b) % n)

/-- The generated axioms' inverse premise reads `n0`'s low word. -/
private theorem low_word {m : List U64} {n0 : U64} {num : Nat}
    (h : (readLimbs m num * (n0.val % 2 ^ 32) + 1) % 2 ^ 32 = 0) :
    Nat.ModEq (2 ^ 32) (readLimbs m num * (BitVec.ofNat 32 n0.val).toNat + 1) 0 := by
  show _ % _ = 0 % _
  rw [BitVec.toNat_ofNat, Nat.zero_mod]
  exact h

/-- `mul_nohw_spec_generated`. Rust ignores the returned 1. -/
theorem nohw (z x y m : Slice U64) (n0 : U64) (num : Usize)
    (hk : 2 ≤ num.val) (hs : 4 * num.val + 60 ≤ 2 ^ 32) (h : Inputs z x y m n0 num.val) :
    low.arm.mont.mul_nohw z x y m n0 num ⦃ r => Output z x y m num.val r ⦄ := by
  obtain ⟨hz, hx, hy, hm, hn⟩ := h
  have hw := low_word hn
  apply WP.spec_mono (mul_nohw_spec_generated z x y m n0 num (by assumption) (by assumption)
    (by assumption) (by assumption) (by assumption) (by assumption) (by assumption))
  intro r hr
  exact hr

/-- `mul_neon_spec_generated`. -/
theorem neon (token : low.arm.cpu.HaveNeon) (z x y m : Slice U64) (n0 : U64) (num : Usize)
    (hd : 8 ∣ num.val) (hk : 8 ≤ num.val) (hs : num.val < 8192) (h : Inputs z x y m n0 num.val) :
    low.arm.mont.mul_neon token z x y m n0 num ⦃ r => Output z x y m num.val r ⦄ := by
  obtain ⟨hz, hx, hy, hm, hn⟩ := h
  have hw := low_word hn
  apply WP.spec_mono (mul_neon_spec_generated token z x y m n0 num (by assumption) (by assumption)
    (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption))
  intro r hr
  exact hr

private theorem inverse (m : Nat) (n0 : U64) (hn : (m * n0.val + 1) % 2 ^ 64 = 0) :
    (m * (n0.val % 2 ^ 32) + 1) % 2 ^ 32 = 0 := by
  rw [Nat.add_mod, Nat.mul_mod_mod, ← Nat.add_mod]
  omega

private theorem inputs {z x y m : Slice U64} {n0 : U64} {num : Nat} (hz : z.length = m.length)
    (h : MontArgs x.val y.val m.val n0) (hn : num ≤ 2 * m.length)
    (hm : wordsNat m.val < 2 ^ (32 * num)) : Inputs z x y m n0 num := by
  obtain ⟨hx, hy, -, -, -, hn0, -⟩ := h
  refine ⟨by rwa [hz], by rwa [show x.length = m.length from hx],
    by rwa [show y.length = m.length from hy], hn, ?_⟩
  rw [readLimbs_eq, Nat.mod_eq_of_lt hm]
  exact inverse _ _ hn0

private theorem output {z x y m r : Slice U64} {n0 : U64} {num : Nat} (hz : z.length = m.length)
    (h : MontArgs x.val y.val m.val n0) (hm : wordsNat m.val < 2 ^ (32 * num))
    (ho : Output z x y m num r) :
    r.length = m.length ∧ wordsNat r.val % 2 ^ (32 * num) < wordsNat m.val ∧
      wordsNat r.val % 2 ^ (32 * num) * 2 ^ (32 * num) % wordsNat m.val =
        wordsNat x.val * wordsNat y.val % wordsNat m.val := by
  obtain ⟨-, -, -, -, hodd, -, hx, hy⟩ := h
  obtain ⟨hl, hr⟩ := ho
  simp only [readLimbs_eq, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt (hx.trans hm),
    Nat.mod_eq_of_lt (hy.trans hm)] at hr
  rw [hr (Nat.mul_le_mul (hx.trans hm).le hy.le)]
  refine ⟨hl.trans hz, Nat.mod_lt _ (by omega), ?_⟩
  by_cases h1 : wordsNat m.val = 1
  · simp only [h1, Nat.mod_one]
  have hc : Nat.Coprime (2 ^ (32 * num)) (wordsNat m.val) :=
    Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hodd))
  have hi := (holInverseMod_spec (by omega) hc.symm).2
  rw [Nat.mod_mul_mod, show ∀ a b c : Nat, a * b * c = c * a * b by intros; ring,
    Nat.mul_mod, hi, Nat.one_mul, Nat.mod_mod]

private theorem full {z x y m : Slice U64} {n0 : U64} {num : Nat} (hz : z.length = m.length)
    (h : MontArgs x.val y.val m.val n0) (hn : num = 2 * m.length)
    (call : Result (Slice U64)) (hc : Inputs z x y m n0 num → call ⦃ r => Output z x y m num r ⦄) :
    call ⦃ r => MontResult x.val y.val m.val r.val ⦄ := by
  have e : 32 * num = 64 * m.val.length := by rw [hn]; change 32 * (2 * m.length) = 64 * m.length; omega
  have hm : wordsNat m.val < 2 ^ (32 * num) := by rw [e]; exact wordsNat_lt' _
  apply WP.spec_mono (hc (inputs hz h hn.le hm))
  intro r hr
  obtain ⟨hl, ht, he⟩ := output hz h hm hr
  have hl' : r.val.length = m.val.length := hl
  have hbound := wordsNat_lt' r.val
  rw [hl'] at hbound
  rw [e, Nat.mod_eq_of_lt hbound] at ht he
  exact ⟨hl', ht, he⟩

/-- For the short integer call use the actual prefix read and written, then
combine its radix with the one extra step in Rust. -/
private theorem shortened {z x y m : Slice U64} {n0 : U64} (hz : z.length = m.length)
    (h : MontArgs x.val y.val m.val n0) (hk : m.length ≤ 128)
    (hm : wordsNat m.val < 2 ^ (32 * (2 * m.length - 1))) (num : Usize)
    (hn : num.val = 2 * m.length - 1) :
    (do let r ← low.arm.mont.mul_nohw z x y m n0 num
        low.arm.mont.reduce_limb r m (UScalar.cast .U32 n0)) ⦃ r => MontResult x.val y.val m.val r.val ⦄ := by
  have hk2 : 2 ≤ m.length := h.2.2.1
  have hn0 : (wordsNat m.val * (UScalar.cast .U32 n0).val + 1) % 2 ^ 32 = 0 := by
    rw [UScalar.cast_val_eq]; exact inverse _ _ h.2.2.2.2.2.1
  have hin : Inputs z x y m n0 num.val := inputs hz h (by omega) (by rwa [hn])
  step with nohw z x y m n0 num (by omega) (by omega) hin as ⟨r, hr⟩
  rw [hn] at hr
  obtain ⟨hl, ht, he⟩ := output hz h hm hr
  apply WP.spec_mono (reduce_limb_spec r m _ hl hk2 hm hn0 ht)
  rintro v ⟨hvl, hvt, hve⟩
  refine ⟨hvl, hvt, ?_⟩
  rw [show 64 * m.val.length = 32 + 32 * (2 * m.length - 1) by
    have : m.val.length = m.length := rfl
    omega, pow_add, ← Nat.mul_assoc, ← Nat.mod_mul_mod, hve, Nat.mod_mul_mod, he]

/-- The declassified bit says exactly that the modulus fits one fewer
assembly limb. -/
private theorem fits_limb (a : U64) :
    low.arm.mont.fits_limb a ⦃ b => b ↔ a.val < 2 ^ 32 ⦄ := by
  unfold low.arm.mont.fits_limb
  step as ⟨w, hw, _⟩
  simp only [decide_eq_true_eq, UScalar.eq_equiv, hw, Nat.shiftRight_eq_div_pow, UScalar.ofNatCore_val_eq]
  omega

/-- Rust dispatch for any operands, including private primes and repeated
inputs. The only CPU hypothesis is that the feature query returns. -/
theorem mont_mul_spec (hc : ∃ t, low.arm.cpu.HaveNeon.check = ok t)
    (z x y m : Slice U64) (n0 : U64) (hz : z.length = m.length) (hk : m.length ≤ 128)
    (h : MontArgs x.val y.val m.val n0) :
    low.arm.mont.mont_mul z x y m n0 ⦃ r => MontResult x.val y.val m.val r.val ⦄ := by
  have hx : x.length = m.length := h.1
  have hy : y.length = m.length := h.2.1
  have hk2 : 2 ≤ m.length := h.2.2.1
  obtain ⟨o, ho⟩ := hc
  unfold low.arm.mont.mont_mul
  step
  step
  step
  step
  step as ⟨num, hn⟩
  have he : num.val = 2 * m.length := by scalar_tac
  simp only [ho, bind_ok]
  cases o
  case' some token =>
    simp only [core.num.Usize.is_multiple_of, UScalar.is_multiple_of, bind_ok]
    split
    · rename_i hd
      have hd' : num.val % 8 = 0 := by simpa using hd
      exact full hz h he _ (neon token z x y m n0 num (Nat.dvd_of_mod_eq_zero hd') (by omega) (by omega))
  all_goals
    rw [ite_eq_left (show m.len > 1#usize by scalar_tac)]
    step as ⟨i, hi⟩
    step as ⟨top, htop⟩
    step with fits_limb top as ⟨b, hb⟩
    simp only [low.ct.into_public, bind_ok]
    split
    · rename_i ht
      have hfit := hb.mp ht
      rw [htop, ← getElem!_pos] at hfit
      have hm := short_bound m.val i.val (by scalar_tac) hfit
      step as ⟨n, hn'⟩
      simp only [lift, bind_ok]
      exact shortened hz h hk hm n (by omega)
    · exact full hz h he _ (nohw z x y m n0 num (by omega) (by omega))

end rind.armv7.mont

namespace rind.armv7

/-- Multiplication and squaring up to the 8192-bit RSA limit. -/
theorem mont_products (hc : ∃ t, low.arm.cpu.HaveNeon.check = ok t) {k : Nat} (hk : k ≤ 128) :
    MontProducts k := by
  constructor
  · intro z x y m n0 hm hz h
    exact mont.mont_mul_spec hc z x y m n0 (hz.trans hm.symm) (hm ▸ hk) h
  · intro z x m n0 hm hz h
    unfold low.arm.mont.mont_sqr
    exact mont.mont_mul_spec hc z x x m n0 (hz.trans hm.symm) (hm ▸ hk) h

end rind.armv7
