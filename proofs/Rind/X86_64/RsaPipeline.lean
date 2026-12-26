module
public import Rind.X86_64.RsaCandidates
public import Rind.X86_64.RsaDerive
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.rsa

/-!
# From prime candidates to a checked private key

The translated swap preserves both candidates' width and parity. The
coefficient is untrusted: every possible word array must pass the same
constructor checks as a key decoded from components.
-/

namespace rind.x86_64.rsaGen
open rind.x86_64.rsa PrivKey

private theorem words_spec (s : Size) (p : PrimeInt) (hp : Candidate s p) :
    low.posint.PosInt.as_words p ⦃ w => w.length = s.words.val ∧ value w = number p ⦄ := by
  have hu : p.used.val ≤ 64 := by rw [hp.1]; exact s.bounds.2
  unfold low.posint.PosInt.as_words
  step as ⟨w,hw,hl⟩
  exact ⟨hl.trans (congrArg UScalar.val hp.1), by simp [value, hw, List.slice, number, lowWords]⟩

theorem ordered_spec (s : Size) (p q : PrimeInt) (hp : Candidate s p) (hq : Candidate s q) :
    mid.rsa_priv.generate.ordered p q s.words ⦃ r =>
      ∃ hi lo, r = .Ok (hi,lo) ∧ Candidate s hi ∧ Candidate s lo ⦄ := by
  have hl := s.bounds.2
  unfold mid.rsa_priv.generate.ordered low.posint.PosInt.less_than
  step with words_spec s p hp as ⟨u,hu,huv⟩
  step with words_spec s q hq as ⟨v,hv,hvv⟩
  step with bignum_cmp_lt_spec u v as ⟨swap,_⟩
  simp only [posint_opaque_eq, bind_ok]
  step as ⟨a,ba,_,ha,hba⟩
  step with words_spec s q hq as ⟨q',hq',hqv⟩
  step with words_spec s p hp as ⟨p',hp',hpv⟩
  step with bignum_mux_spec swap a q' p' (by omega) (by omega) as ⟨hi,hhi,hiv⟩
  step as ⟨b,bb,_,hb,hbb⟩
  step with bignum_mux_spec swap b p' q' (by omega) (by omega) as ⟨lo,hlo,lov⟩
  step as ⟨hi',hhi',hhi'l⟩
  step with from_words_spec 64#usize hi' (by scalar_tac) as ⟨r,x,hr,hxu,hx,hxc⟩
  simp only [hr, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  step as ⟨lo',hlo',hlo'l⟩
  step with from_words_spec 64#usize lo' (by scalar_tac) as ⟨r',y,hr',hyu,hy,hyc⟩
  simp only [hr', bind_ok, WP.spec_ok]
  have heq : hi'.val = hi.val := by
    rw [hhi', List.slice, List.drop_zero, Nat.sub_zero, Array.to_slice, Slice.from_val, back_take _ ba hba hi _ (by omega) hl]
  have leq : lo'.val = lo.val := by
    rw [hlo', List.slice, List.drop_zero, Nat.sub_zero, Array.to_slice, Slice.from_val, back_take _ bb hbb lo _ (by omega) hl]
  refine ⟨x,y,rfl,⟨UScalar.eq_of_val_eq (by omega),hxc,?_⟩,⟨UScalar.eq_of_val_eq (by omega),hyc,?_⟩⟩
  · rw [number,hx,heq,hiv]; split
    · rw [show wordsNat q'.val = number q from hqv]; exact hq.2.2
    · rw [show wordsNat p'.val = number p from hpv]; exact hp.2.2
  · rw [number,hy,leq,lov]; split
    · rw [show wordsNat p'.val = number p from hpv]; exact hp.2.2
    · rw [show wordsNat q'.val = number q from hqv]; exact hq.2.2

/-- `mod_inverse` writes only the modulus's words, whatever its inputs, and
inverts a coprime value modulo an odd modulus above 1. -/
theorem inverse_spec (q p : PrimeInt) (hp : p.used.val ≤ 64) :
    low.posint.PosInt.mod_inverse q p ⦃ i => i.used = p.used ∧ Clean i ∧
      (Nat.Coprime (wordsNat (lowWords q p.used)) (number p) → number p % 2 = 1 → number p ≠ 1 →
        number i < number p ∧ wordsNat (lowWords q p.used) * number i % number p = 1) ⦄ := by
  unfold low.posint.PosInt.mod_inverse low.posint.PosInt.zero low.posint.PosInt.as_mut_words
    low.posint.PosInt.as_words low.posint.PosInt.as_words_with_len_of
  step as ⟨_⟩
  · decide +kernel
  step as ⟨x, hx, hxl, hback⟩
  obtain ⟨s, back⟩ := x
  dsimp only at *
  step as ⟨s1, hs1, hs1l⟩
  step as ⟨s2, hs2, hs2l⟩
  have hs1v : s1.val = lowWords q p.used := by simp [lowWords, hs1]
  have hs2v : s2.val = lowWords p p.used := by simp [lowWords, hs2]
  step as ⟨i, hi⟩
  step as ⟨t, _, _, ht⟩
  step with bignum_modinv_spec s s1 s2 t (by omega) (by omega) (by omega) (by omega)
    as ⟨s4, t4, hl, hv⟩
  have hl' : s4.length = p.used.val := by omega
  obtain ⟨hlow, hhigh⟩ :=
    mont_into_post { p with words := Array.repeat 64#usize 0#u64 } p back hback hp s4 hl'
  have hzero : (back s4).val.drop p.used.val = List.replicate (64 - p.used.val) 0#u64 := by
    rw [hhigh]
    change List.drop _ (Array.repeat 64#usize 0#u64).val = _
    rw [Array.repeat_val, List.drop_replicate]
    rfl
  have hnum : number { words := back s4, used := p.used } = wordsNat s4.val := congrArg _ hlow
  rw [hs1v, hs2v] at hv
  refine ⟨?_, by rw [hnum]; exact hv⟩
  unfold Clean
  conv_lhs => rw [← List.take_append_drop p.used.val (back s4).val, hzero]
  rw [wordsNat_append, wordsNat_replicate_zero, mul_zero, add_zero]
  rfl

/-- The generated key meets the bounds used in the size-specific signing proofs. -/
def GeneratedKeys (s : Size) (key : high.rsa.SigningKey) (pk : high.rsa.VerifyingKey) : Prop :=
  ∃ n d p q dp dq iq, RsaKeysOf key pk n 65537 d p q dp dq iq ∧ n.size = 2 * s.bits ∧
    p.size ≤ s.bits ∧ q.size ≤ s.bits ∧ d < Nat.lcm (p - 1) (q - 1)

/-- `GeneratedKeys` for a signing key pair. -/
abbrev GeneratedPair (s : Size) (kp : high.signature.rsa.KeyPair) : Prop :=
  GeneratedKeys s kp.key kp.public.key

def Returned (s : Size) (key : high.rsa.SigningKey) : Prop :=
  GeneratedKeys s key key.public

set_option maxHeartbeats 800000 in
theorem finish_spec (h : Runs) (held : low.entry.Entry.assert_held = ok ()) (hi : IfmaCheckReturns)
    (hl : ∀ o, low.x86_64.cpu.HaveBmi2Adx.check = ok o → o.isSome → LinuxBuild)
    (s : Size) (p q : PrimeInt) (hp : Candidate s p) (hq : Candidate s q) :
    mid.rsa_priv.generate.finish p q s.words ⦃ r => match r with
      | .Ok (some key) => Returned s key
      | _ => True ⦄ := by
  obtain ⟨hbits,hwidth⟩ := s.bounds
  have hlen : 0 < s.words.val := by unfold Size.bits at hbits; omega
  have hpos := Nat.two_pow_pos (s.bits - 3)
  have hp' := hp.2.2
  have hq' := hq.2.2
  have hpu : p.used.val ≤ 64 := by rw [hp.1]; exact hwidth
  have hqu : q.used.val ≤ 64 := by rw [hq.1]; exact hwidth
  unfold mid.rsa_priv.generate.finish
  step with words_spec s p hp as ⟨u,hu,huv⟩
  step with words_spec s q hq as ⟨v,hv,hvv⟩
  step with exponents_derive_spec u v (by omega) (by omega) (by omega)
    (by rw [huv]; have := hp'.1; omega) (by rw [hvv]; have := hq'.1; omega)
    (by rw [huv]; exact hp'.2.2) (by rw [hvv]; exact hq'.2.2) as ⟨opt,hd⟩
  cases opt with
  | none => simp [WP.spec_ok]
  | some k =>
    simp only [hu,huv,hvv] at hd
    step with inverse_spec q p hpu as ⟨iq,hiu,hic,_⟩
    replace hiu : iq.used.val ≤ 64 := by rw [hiu]; exact hpu
    step with posint_mul_spec 128#usize p q (by decide) hpu hqu as ⟨n,hnu,hnv⟩
    simp only [mid.rsa_priv.generate.public, low.ct.into_public, bind_ok]
    step as ⟨wide,hwide⟩
    step as ⟨a,ha,hal⟩
    step with from_words_spec 128#usize a (by scalar_tac) as ⟨r,d,hr,hdu,hdv,_⟩
    simp only [hr,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
    step as ⟨b,hb,hbl⟩
    step with from_words_spec 64#usize b (by scalar_tac) as ⟨r,dp,hr,hdpu,_,hdpc⟩
    simp only [hr,bind_ok]
    step as ⟨c,hc,hcl⟩
    step with from_words_spec 64#usize c (by scalar_tac) as ⟨r,dq,hr,hdqu,_,hdqc⟩
    have he : core.convert.num.FromU64U32.from mid.rsa_priv.exponents.PUBLIC_EXPONENT =
        65537#u64 := by unfold mid.rsa_priv.exponents.PUBLIC_EXPONENT; rfl
    simp only [hr,bind_ok,he]
    obtain ⟨-, -, ⟨o, ho⟩, -⟩ := id h
    step with rsa_private_key_new_spec h held hi p q dp dq iq d n 65537#u64 hpu hqu (by omega) (by omega)
      hiu (by omega) (by omega) hp.2.1 hq.2.1 hdpc hdqc hic (mont_products o ho (hl o ho)) as ⟨res,hr⟩
    cases res with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | Ok key =>
      simp only [bind_ok, WP.spec_ok]
      obtain ⟨hinv,hn',he',hw,hp0,hq0,hd0,hdp,hdq,hiq,hok⟩ := hr
      refine ⟨_,_,number p,number q,_,_,_,⟨hinv,rfl,public_loaded hinv hn' (by rw [he']; rfl),
        hd0,hp0,hq0,hdp,hdq,hiq,hw,hok.crt,hok.nMin⟩,?_,Nat.size_le.mpr hp'.2.1,Nat.size_le.mpr hq'.2.1,?_⟩
      · rw [hnv]; exact full_product (by omega) hp' hq'
      · rw [hdv, ha]
        simpa [List.slice, show wide.val = 2 * s.words.val by omega] using hd

end rind.x86_64.rsaGen
