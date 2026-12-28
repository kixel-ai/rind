module
public import Rind.X86_64.RsaExp
public import Rind.X86_64.RsaIfma
-- armv7: public import Rind.Armv7.Mont
-- COPY-BEGIN x86_64
public import Rind.X86_64.RsazPosInt
-- COPY-END x86_64
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.rsa

-- COPY-BEGIN x86_64
/-!
# RSA's private operation on x86_64

`RsaPrivateKey::private_op` is RFC 8017's RSASP1 in its CRT form: two
exponentiations modulo the primes, by `PosInt::mod_exp_pair`, recombined by
Garner's formula, then checked by the public operation. This proves it for a
key meeting `PrivKeyInv`. BMI2 and ADX use the IFMA CRT when configured
and the Montgomery path otherwise. AVX2 without BMI2 and ADX uses RSAZ
for 16-word factors. Both fixed-width paths read zero-extended exponents.
Every other factor width admitted by `PrivKeyInv` uses the Montgomery
dispatcher, including the 24-word fused windows and partially filled rows. `RsaPrivKey.lean`'s `rsa_private_key_new_spec` proves that
`RsaPrivateKey::new` establishes `PrivKeyInv`.
-/
-- COPY-END x86_64
-- arm: /-! RSA private-key arithmetic and the invariant established by loading on aarch64. -/

namespace rind.x86_64

open rind.x86_64.rsa

/-- `fixed_one` is one at `n`'s width. -/
theorem fixed_one_spec {N : Usize} (n : low.posint.PosInt N) (hk : 1 ≤ n.used.val)
    (hkN : n.used.val ≤ N.val) :
    low.posint.PosInt.fixed_one n ⦃ r => r.used = n.used ∧ wordsNat (lowWords r n.used) = 1 ⦄ := by
  unfold low.posint.PosInt.fixed_one low.posint.PosInt.one low.posint.PosInt.zero
    low.posint.PosInt.expand
  step*
  subst x_post
  have hv : ((Array.repeat N 0#u64).set 0#usize 1#u64).val = (List.replicate N.val 0#u64).set 0 1#u64 := by
    simp [Array.repeat_val]
  obtain ⟨j, hj⟩ : ∃ j, N.val = j + 1 := ⟨N.val - 1, by omega⟩
  obtain ⟨i, hi⟩ : ∃ i, n.used.val = i + 1 := ⟨n.used.val - 1, by omega⟩
  simp only [lowWords, hv, hj, hi, List.replicate_succ, List.set_cons_zero, List.take_succ_cons,
    wordsNat_cons, List.take_replicate, wordsNat_replicate_zero]
  simp

/-- `PosInt::mont_mul`, a Montgomery product at `n`'s width. -/
theorem posint_mont_mul_spec {N : Usize} (self v n : low.posint.PosInt N) (n0 : U64)
    (hP : MontProducts n.used.val) (hk : n.used.val ≤ N.val)
    (hargs : MontArgs (lowWords self n.used) (lowWords v n.used) (lowWords n n.used) n0) :
    low.posint.PosInt.mont_mul self v n n0 ⦃ r => r.used = n.used ∧
      MontResult (lowWords self n.used) (lowWords v n.used) (lowWords n n.used) (lowWords r n.used) ⦄ := by
  unfold low.posint.PosInt.mont_mul low.posint.PosInt.zero
  simp only [bind_ok]
  apply WP.spec_mono (mont_mul_into_spec self v _ n n0 hP hk hargs)
  rintro r ⟨h1, h2, -⟩
  exact ⟨h1, h2⟩

/-- `to_montgomery` takes `self`, below `n`, into the Montgomery domain, given
`montifier`, which is `R² mod n`. -/
theorem to_montgomery_spec {N : Usize} (self montifier n : low.posint.PosInt N)
    (hP : MontProducts n.used.val) (hk2 : 2 ≤ n.used.val) (hk29 : n.used.val < 2 ^ 29)
    (hk : n.used.val ≤ N.val)
    (hodd : wordsNat (lowWords n n.used) % 2 = 1)
    (hx : wordsNat (lowWords self n.used) < wordsNat (lowWords n n.used))
    (hmont : wordsNat (lowWords montifier n.used) = 2 ^ (128 * n.used.val) % wordsNat (lowWords n n.used)) :
    low.posint.PosInt.to_montgomery self montifier n ⦃ r => r.used = n.used ∧
      MontPow (wordsNat (lowWords n n.used)) (2 ^ (64 * n.used.val)) (wordsNat (lowWords self n.used)) 1
        (lowWords r n.used) ⦄ := by
  unfold low.posint.PosInt.to_montgomery
  step with mont_neg_inverse_spec n (by omega) hk hodd as ⟨i, hi⟩
  have hM0 : 0 < wordsNat (lowWords n n.used) := by omega
  step with posint_mont_mul_spec self montifier n i hP hk
    (mont_args_of self montifier n i hk hk2 hk29 hodd hi hx (by rw [hmont]; exact Nat.mod_lt _ hM0))
    as ⟨r, hru, hr⟩
  refine ⟨hru, hr.2.1, ?_⟩
  apply mont_cancel (coprime_two_pow_odd hodd (64 * n.used.val))
  have h2 := hr.2.2
  rw [lowWords_length n hk] at h2
  have hRR : 2 ^ (128 * n.used.val) = 2 ^ (64 * n.used.val) * 2 ^ (64 * n.used.val) := by
    rw [← pow_add]; ring_nf
  unfold Nat.ModEq
  rw [h2, hmont, Nat.mul_mod_mod, hRR, pow_one, mul_assoc]

-- COPY-BEGIN not-aarch64
/-- `from_montgomery` takes what stands for `C^t` in the Montgomery domain out
of it: `C^t mod n`. -/
theorem from_montgomery_spec {N : Usize} (self n : low.posint.PosInt N)
    (hP : MontProducts n.used.val) (hk2 : 2 ≤ n.used.val) (hk29 : n.used.val < 2 ^ 29)
    (hk : n.used.val ≤ N.val)
    (hodd : wordsNat (lowWords n n.used) % 2 = 1) (hM1 : 1 < wordsNat (lowWords n n.used))
    (C t : Nat)
    (hx : MontPow (wordsNat (lowWords n n.used)) (2 ^ (64 * n.used.val)) C t (lowWords self n.used)) :
    low.posint.PosInt.from_montgomery self n ⦃ r => r.used = n.used ∧
      wordsNat (lowWords r n.used) = C ^ t % wordsNat (lowWords n n.used) ⦄ := by
  unfold low.posint.PosInt.from_montgomery
  step with fixed_one_spec n (by omega) hk as ⟨one, hou, hov⟩
  step with mont_neg_inverse_spec n (by omega) hk hodd as ⟨i, hi⟩
  step with posint_mont_mul_spec self one n i hP hk
    (mont_args_of self one n i hk hk2 hk29 hodd hi hx.1 (by rw [hov]; exact hM1)) as ⟨r, hru, hr⟩
  refine ⟨hru, ?_⟩
  have h2 := hr.2.2
  rw [lowWords_length n hk, hov, mul_one] at h2
  have hc : wordsNat (lowWords r n.used) ≡ C ^ t [MOD wordsNat (lowWords n n.used)] :=
    mont_cancel (coprime_two_pow_odd hodd (64 * n.used.val)) (h2.trans hx.2)
  rw [← Nat.mod_eq_of_lt hr.2.1]
  exact hc

-- COPY-END not-aarch64
-- COPY-BEGIN x86_64
/-- Modular exponentiation after the RSAZ check selects the Montgomery path. -/
theorem mod_exp_mont_spec {N : Usize} (havx : ∃ t, low.x86_64.cpu.HaveAvx2.check = ok t)
    (adx : Option low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok adx)
-- COPY-END x86_64
-- arm: /-- Modular exponentiation for 16- and 32-word RSA factors. -/
-- arm: theorem mod_exp_spec {N : Usize}
    (self e n montifier : low.posint.PosInt N) (n0 : U64)
-- COPY-BEGIN x86_64
    (hsel : low.posint.PosInt.rsaz e n = ok none) (hpower : Power5Runs adx n.used.val)
    (hP : MontProducts n.used.val) (hk : 2 ≤ n.used.val ∧ n.used.val ≤ 64) (hN : n.used.val ≤ N.val)
-- COPY-END x86_64
-- arm:     (hP : MontProducts n.used.val) (hk : n.used.val = 16 ∨ n.used.val = 32) (hN : n.used.val ≤ N.val)
    (he : e.used.val ≤ N.val) (hel : 64 * e.used.val ≤ Usize.max)
    (hodd : wordsNat (lowWords n n.used) % 2 = 1) (hM1 : 1 < wordsNat (lowWords n n.used))
    (hn0 : (wordsNat (lowWords n n.used) * n0.val + 1) % 2 ^ 64 = 0)
    (hmont : wordsNat (lowWords montifier n.used) = 2 ^ (128 * n.used.val) % wordsNat (lowWords n n.used))
    (hx : wordsNat (lowWords self n.used) < wordsNat (lowWords n n.used)) :
    low.posint.PosInt.mod_exp self e n montifier n0 ⦃ r => r.used = n.used ∧
      wordsNat (lowWords r n.used) =
        wordsNat (lowWords self n.used) ^ wordsNat (lowWords e e.used) % wordsNat (lowWords n n.used) ⦄ := by
  have hk2 : 2 ≤ n.used.val := by omega
  have hM0 : 0 < wordsNat (lowWords n n.used) := by omega
  have hR : Nat.Coprime (2 ^ (64 * n.used.val)) (wordsNat (lowWords n n.used)) :=
    coprime_two_pow_odd hodd _
  unfold low.posint.PosInt.mod_exp
-- COPY-BEGIN x86_64
  simp only [hsel, bind_ok]
-- COPY-END x86_64
  step with fixed_one_spec n (by omega) hN as ⟨one, hou, hov⟩
  step with posint_mont_mul_spec one montifier n n0 hP hN
    (mont_args_of one montifier n n0 hN hk2 (by omega) hodd hn0 (by rw [hov]; exact hM1)
      (by rw [hmont]; exact Nat.mod_lt _ hM0)) as ⟨om, homu, hom⟩
  have homp : MontPow (wordsNat (lowWords n n.used)) (2 ^ (64 * n.used.val))
      (wordsNat (lowWords self n.used)) 0 (lowWords om n.used) := by
    refine ⟨hom.2.1, ?_⟩
    apply mont_cancel hR
    have h2 := hom.2.2
    rw [lowWords_length n hN, hov, one_mul, hmont, Nat.mod_mod] at h2
    have hRR : 2 ^ (128 * n.used.val) = 2 ^ (64 * n.used.val) * 2 ^ (64 * n.used.val) := by
      rw [← pow_add]; ring_nf
    unfold Nat.ModEq
    rw [h2, hRR, pow_zero, one_mul]
  step with to_montgomery_spec self montifier n hP hk2 (by omega) hN hodd hx hmont as ⟨sm, hsmu, hsm⟩
-- COPY-BEGIN x86_64
  have hw : ExpWidth n.used.val := ⟨hk2, by omega, by omega, by scalar_tac⟩
  step with posint_mont_exp_spec havx adx hadx sm om e n n0 (wordsNat (lowWords self n.used)) hP hw hpower hN he hel
    hodd hn0 hsm homp as ⟨pe, hpeu, hpe⟩
  step with from_montgomery_spec pe n hP hk2 (by omega) hN hodd hM1 _ _ hpe as ⟨r, hru, hr⟩
-- COPY-END x86_64
-- arm:   step with posint_mont_exp_spec (mont_gather _) sm om e n n0 (wordsNat (lowWords self n.used)) hP hk2
-- arm:     (by omega) (by scalar_tac) hN he hel hodd hn0 hsm homu homp as ⟨pe, hpeu, hpe⟩
-- armv7:   step with from_montgomery_spec pe n hP hk2 (by omega) hN hodd hM1 _ _ hpe as ⟨r, hru, hr⟩
-- aarch64:   step with from_montgomery_spec pe n hpeu hN hodd hM1 _ _ hpe as ⟨r, hru, hr⟩
  exact ⟨hru, hr⟩

/-- What `mod_exp` takes, as `x` holds it: a CRT modulus, odd and
above one, whose Montgomery products return their results, its montifier,
`R² mod n`, and `n0`, `-n⁻¹ mod 2^64`, an exponent no wider than `N`, and a
base below the modulus. -/
def ModExpArgs {N : Usize} (x : low.posint.ModExp N) : Prop :=
-- COPY-BEGIN x86_64
  MontProducts x.n.used.val ∧ (2 ≤ x.n.used.val ∧ x.n.used.val ≤ 64) ∧ x.n.used.val ≤ N.val ∧
-- COPY-END x86_64
-- arm:   MontProducts x.n.used.val ∧ (x.n.used.val = 16 ∨ x.n.used.val = 32) ∧ x.n.used.val ≤ N.val ∧
    x.e.used.val ≤ N.val ∧ 64 * x.e.used.val ≤ Usize.max ∧
    wordsNat (lowWords x.n x.n.used) % 2 = 1 ∧ 1 < wordsNat (lowWords x.n x.n.used) ∧
    (wordsNat (lowWords x.n x.n.used) * x.n_0.val + 1) % 2 ^ 64 = 0 ∧
    wordsNat (lowWords x.n_montifier x.n.used) =
      2 ^ (128 * x.n.used.val) % wordsNat (lowWords x.n x.n.used) ∧
    wordsNat (lowWords x.base x.n.used) < wordsNat (lowWords x.n x.n.used)

/-- What `mod_exp` returns for `x`: `base^e mod n`, at `n`'s width. -/
def ModExpResult {N : Usize} (x : low.posint.ModExp N) (r : low.posint.PosInt N) : Prop :=
  r.used = x.n.used ∧ wordsNat (lowWords r x.n.used) =
    wordsNat (lowWords x.base x.n.used) ^ wordsNat (lowWords x.e x.e.used) % wordsNat (lowWords x.n x.n.used)

-- arm: /-- The two CRT exponentiations use the same Montgomery algorithm. -/
-- arm: theorem mod_exp_pair_spec {N : Usize}
-- arm:     (x y : low.posint.ModExp N) (hx : ModExpArgs x) (hy : ModExpArgs y) :
-- arm:     low.posint.PosInt.mod_exp_pair x y ⦃ r => ModExpResult x r.1 ∧ ModExpResult y r.2 ⦄ := by
-- arm:   unfold low.posint.PosInt.mod_exp_pair
-- arm:   obtain ⟨hP, hk, hN, he, hel, hodd, hM1, hn0, hmont, hb⟩ := hx
-- arm:   step with mod_exp_spec x.base x.e x.n x.n_montifier x.n_0 hP hk hN he hel hodd hM1 hn0
-- arm:     hmont hb as ⟨r1, h1u, h1v⟩
-- arm:   obtain ⟨hP', hk', hN', he', hel', hodd', hM1', hn0', hmont', hb'⟩ := hy
-- arm:   step with mod_exp_spec y.base y.e y.n y.n_montifier y.n_0 hP' hk' hN' he' hel' hodd' hM1'
-- arm:     hn0' hmont' hb' as ⟨r2, h2u, h2v⟩
-- arm:   exact ⟨⟨h1u, h1v⟩, ⟨h2u, h2v⟩⟩

-- COPY-BEGIN x86_64
/-- Reading the exponent at the CRT factor width preserves its value. -/
def ExponentFits {N : Usize} (e : low.posint.PosInt N) (k : Nat) : Prop :=
  e.used.val ≤ k ∧ wordsNat (lowWords e k) = wordsNat (lowWords e e.used)

set_option exponentiation.threshold 2100 in
theorem rsaz_dispatch_spec {N : Usize} (t : low.x86_64.cpu.HaveAvx2)
    (havx : low.x86_64.cpu.HaveAvx2.check = ok (some t))
    (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok none)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (x : low.posint.ModExp N) (hx : ModExpArgs x) (hk : x.n.used.val = 16)
    (he : ExponentFits x.e 16) :
    low.posint.PosInt.mod_exp x.base x.e x.n x.n_montifier x.n_0 ⦃ r => ModExpResult x r ⦄ := by
  obtain ⟨-, -, hN, -, -, odd, -, inv, rr, lt⟩ := hx
  rw [hk] at hN odd inv rr lt
  have sel : low.posint.PosInt.rsaz x.e x.n = ok (some t) := by
    have hn : x.n.used = 16#usize := UScalar.eq_of_val_eq hk
    have hle : ¬ x.e.used > 16#usize := by have := he.1; scalar_tac
    simp [low.posint.PosInt.rsaz, low.x86_64.rsaz.Rsaz.check, hadx, havx, hn, hle,
      core.option.Option.is_some, core.option.Option.Insts.CoreOpsTry_traitTry.branch]
  simp only [low.posint.PosInt.mod_exp, sel, bind_ok]
  step with mod_exp_rsaz_spec t hmcdt x.base x.e x.n x.n_montifier x.n_0 hN odd inv rr lt
    as ⟨o,r,ho,hu,hr⟩
  subst o
  simp only [WP.spec_ok, ModExpResult, hk, hu, hr, he.2, and_self]

/-- The two optional assembly paths, required only when the CPU and width select them. -/
def CrtProducts (adx : Option low.x86_64.cpu.HaveBmi2Adx) (k : Nat) : Prop :=
  MontProducts k ∧ Power5Runs adx k ∧
    (adx = none → k = 16 → ∀ t, low.x86_64.cpu.HaveAvx2.check = ok (some t) →
      ∀ {N : Usize} (x : low.posint.ModExp N), ModExpArgs x → x.n.used.val = 16 →
        ExponentFits x.e 16 →
        low.posint.PosInt.mod_exp x.base x.e x.n x.n_montifier x.n_0 ⦃ r => ModExpResult x r ⦄)

/-- All CPU tiers, with the extra state guard only for RSAZ. -/
theorem crt_products {k : Nat} (adx : Option low.x86_64.cpu.HaveBmi2Adx)
    (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok adx) (hlinux : adx.isSome → LinuxBuild)
    (hbmi1 : ∃ t, low.x86_64.cpu.HaveBmi1Bmi2Adx.check = ok t)
    (hmcdt : adx = none → k = 16 → ∃ g, low.mcdt.Mcdt.enter = ok g) : CrtProducts adx k :=
  ⟨mont_products adx hadx hlinux, power5_runs hbmi1, fun h hk t ha =>
    rsaz_dispatch_spec t ha (by rw [hadx,h]) (hmcdt h hk)⟩

/-- The two Karatsuba widths need neither RSAZ nor a fused window. -/
theorem karatsuba_crt {k : Nat} (t : low.x86_64.cpu.HaveBmi2Adx)
    (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok (some t)) (hk : k = 16 ∨ k = 32) :
    CrtProducts (some t) k :=
  ⟨karatsuba_products (some t) hadx rfl hk, fun _ h => by simp at h; omega, by simp⟩

/-- RSAZ handles 16-word CRT factors on AVX2 without ADX. All other
combinations use the Montgomery window loop. -/
theorem mod_exp_spec {N : Usize} (havx : ∃ t, low.x86_64.cpu.HaveAvx2.check = ok t)
    (adx : Option low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok adx)
    (x : low.posint.ModExp N) (hx : ModExpArgs x) (hf : ExponentFits x.e x.n.used.val)
    (hc : CrtProducts adx x.n.used.val) :
    low.posint.PosInt.mod_exp x.base x.e x.n x.n_montifier x.n_0 ⦃ r => ModExpResult x r ⦄ := by
  by_cases hs : adx = none ∧ x.n.used.val = 16 ∧ ∃ t, low.x86_64.cpu.HaveAvx2.check = ok (some t)
  · obtain ⟨hn,hk,t,ht⟩ := hs
    rw [hk] at hf
    exact hc.2.2 hn hk t ht x hx hk hf
  have sel : low.posint.PosInt.rsaz x.e x.n = ok none := by
    obtain ⟨avx,ha⟩ := havx
    cases adx <;> cases avx <;>
      simp [low.posint.PosInt.rsaz, low.x86_64.rsaz.Rsaz.check, hadx, ha,
        core.option.Option.is_some, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
    rename_i t
    exact fun hk => (hs ⟨rfl,hk,t,ha⟩).elim
  obtain ⟨hp,hk,hN,he,hel,odd,hm,inv,rr,lt⟩ := hx
  exact mod_exp_mont_spec havx adx hadx x.base x.e x.n x.n_montifier x.n_0 sel hc.2.1
    hp hk hN he hel odd hm inv rr lt

/-- Both factor exponentiations follow the dispatcher independently. -/
theorem mod_exp_pair_spec {N : Usize} (havx : ∃ t, low.x86_64.cpu.HaveAvx2.check = ok t)
    (adx : Option low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok adx)
    (x y : low.posint.ModExp N) (hx : ModExpArgs x) (hy : ModExpArgs y)
    (fx : ExponentFits x.e x.n.used.val) (fy : ExponentFits y.e y.n.used.val)
    (hc : CrtProducts adx x.n.used.val) (heq : y.n.used = x.n.used) :
    low.posint.PosInt.mod_exp_pair x y ⦃ r => ModExpResult x r.1 ∧ ModExpResult y r.2 ⦄ := by
  unfold low.posint.PosInt.mod_exp_pair
  step with mod_exp_spec havx adx hadx x hx fx hc as ⟨r,hr⟩
  step with mod_exp_spec havx adx hadx y hy fy (by rw [heq]; exact hc) as ⟨s,hs⟩
  exact ⟨hr,hs⟩

/-- The only part of CRT recombination that depends on the exponentiation backend. -/
def CrtPair (key : mid.rsa_priv.RsaPrivateKey) : Prop :=
  ∀ a b,
    let x := low.posint.ModExp.mk a key.dp key.p key.p_montifier key.p0
    let y := low.posint.ModExp.mk b key.dq key.q key.q_montifier key.q0
    ModExpArgs x → ModExpArgs y →
      low.posint.PosInt.mod_exp_pair x y ⦃ r => ModExpResult x r.1 ∧ ModExpResult y r.2 ⦄
-- COPY-END x86_64

/-- `mont_redc` at `n`'s width `k`: `self·R⁻¹ mod n`, for `self` below `R·n`,
where `R = 2^(64k)`. -/
theorem mont_redc_spec {N M : Usize} (self : low.posint.PosInt N) (n : low.posint.PosInt M)
    (hk : n.used.val ≤ M.val) (hk61 : n.used.val < 2 ^ 61 /- armv7: ∧ n.used.val ≤ 128 ∧ 1 ≤ n.used.val -/) (hsu : self.used.val ≤ N.val)
    (hs61 : self.used.val < 2 ^ 61) (hodd : wordsNat (lowWords n n.used) % 2 = 1)
    (hX : wordsNat (lowWords self self.used) < 2 ^ (64 * n.used.val) * wordsNat (lowWords n n.used)) :
    low.posint.PosInt.mont_redc self n ⦃ r => r.used = n.used ∧
      ∀ i, 2 ^ (64 * n.used.val) * i % wordsNat (lowWords n n.used) = 1 % wordsNat (lowWords n n.used) →
        wordsNat (lowWords r n.used) = i * wordsNat (lowWords self self.used) % wordsNat (lowWords n n.used) ⦄ := by
  unfold low.posint.PosInt.mont_redc low.posint.PosInt.as_mut_words low.posint.PosInt.as_words
    low.posint.PosInt.zero
  step*
  obtain ⟨s, back⟩ := x
  dsimp only at *
  step as ⟨s1, hs1v, hs1l⟩
  step as ⟨s2, hs2v, hs2l⟩
  have hs1 : s1.val = lowWords self self.used := by simp [hs1v, lowWords]
  have hs2 : s2.val = lowWords n n.used := by simp [hs2v, lowWords]
  have hcv : (UScalar.cast UScalarTy.U64 s2.len).val = n.used.val := by
    simp only [UScalar.cast_val_eq, Slice.len_val, UScalarTy.numBits]
    rw [hs2l]; apply Nat.mod_eq_of_lt; scalar_tac
  simp only [lift, bind_ok]
  have hMR : wordsNat (lowWords n n.used) < 2 ^ (64 * n.used.val) := by
    have := wordsNat_lt' (lowWords n n.used); rwa [lowWords_length n hk] at this
  have hXR : wordsNat (lowWords self self.used) < 2 ^ (64 * (n.used.val + n.used.val)) := by
    rw [mul_add, pow_add]
    exact lt_of_lt_of_le hX (Nat.mul_le_mul_left _ hMR.le)
-- COPY-BEGIN not-armv7
  step with bignum_montredc_spec s s1 s2 (UScalar.cast UScalarTy.U64 s2.len) (by rw [hs2l, x_post1])
    (by rw [hcv]; omega) (by rw [hs1l]; omega) as ⟨s3, hs3l, hs3⟩
-- COPY-END not-armv7
-- armv7:   step with bignum_montredc_spec s s1 s2 (UScalar.cast UScalarTy.U64 s2.len) (by rw [hs2l, x_post1])
-- armv7:     (by omega) (by omega) (by omega) (by rw [hs2]; exact hodd)
-- armv7:     (by rw [hcv, hs1, hs2, x_post1, Nat.mod_eq_of_lt hXR]; exact hX) as ⟨s3, hs3l, hs3⟩
  intro i hi
  obtain ⟨h1, -⟩ := mont_into_post ({ n with words := Array.repeat M 0#u64 } : low.posint.PosInt M) n back
    x_post2 hk s3 (by rw [hs3l, x_post1])
  rw [hcv, x_post1, hs1, hs2] at hs3
-- COPY-BEGIN not-armv7
  rw [h1, hs3 hodd (by rw [Nat.mod_eq_of_lt hXR]; exact hX.le) i hi, Nat.mod_eq_of_lt hXR]
-- COPY-END not-armv7
-- armv7:   rw [h1, hs3 i hi, Nat.mod_eq_of_lt hXR]

/-- `reduce` at `n`'s width `k`: `self mod n`, for `self` below `R·n`, where
`R = 2^(64k)`, given `n`'s montifier, `R² mod n`. -/
theorem posint_reduce_spec {N M : Usize} (self : low.posint.PosInt N) (n montifier : low.posint.PosInt M)
    (hMN : M.val < N.val) (hP : MontProducts n.used.val) (hk2 : 2 ≤ n.used.val) (hk : n.used.val ≤ M.val)
    (hk29 : n.used.val < 2 ^ 29 /- armv7: ∧ n.used.val ≤ 128 -/) (hsu : self.used.val ≤ N.val) (hs61 : self.used.val < 2 ^ 61)
    (hodd : wordsNat (lowWords n n.used) % 2 = 1) (hM1 : 1 < wordsNat (lowWords n n.used))
    (hmont : wordsNat (lowWords montifier n.used) = 2 ^ (128 * n.used.val) % wordsNat (lowWords n n.used))
    (hX : wordsNat (lowWords self self.used) < 2 ^ (64 * n.used.val) * wordsNat (lowWords n n.used)) :
    low.posint.PosInt.reduce self n montifier ⦃ r => r.used = n.used ∧
      wordsNat (lowWords r n.used) = wordsNat (lowWords self self.used) % wordsNat (lowWords n n.used) ⦄ := by
  unfold low.posint.PosInt.reduce
  step
  step with mont_redc_spec self n hk (by omega) hsu hs61 hodd hX as ⟨r1, hr1u, hr1⟩
  obtain ⟨i, -, hi⟩ := Nat.exists_mul_mod_eq_one_of_coprime (coprime_two_pow_odd hodd (64 * n.used.val)) hM1
  have hr1v := hr1 i (by rw [hi, Nat.mod_eq_of_lt hM1])
  have hM0 : 0 < wordsNat (lowWords n n.used) := by omega
  step with to_montgomery_spec r1 montifier n hP hk2 (by omega) hk hodd (by rw [hr1v]; exact Nat.mod_lt _ hM0) hmont
    as ⟨r, hru, hr⟩
  refine ⟨hru, ?_⟩
  have hc : wordsNat (lowWords r n.used) ≡ wordsNat (lowWords self self.used) [MOD wordsNat (lowWords n n.used)] := by
    refine hr.2.trans ?_
    rw [pow_one, hr1v]
    unfold Nat.ModEq
    rw [Nat.mod_mul_mod, show i * wordsNat (lowWords self self.used) * 2 ^ (64 * n.used.val) =
      wordsNat (lowWords self self.used) * (2 ^ (64 * n.used.val) * i) by ring, Nat.mul_mod, hi, mul_one,
      Nat.mod_mod]
  rw [← Nat.mod_eq_of_lt hr.1]
  exact hc

/-- `widen` copies `self`'s words below its width into a wider integer, zero
above. -/
theorem widen_spec {N : Usize} (M : Usize) (self : low.posint.PosInt N) (hNM : N.val ≤ M.val)
    (hsu : self.used.val ≤ N.val) :
    low.posint.PosInt.widen M self ⦃ r => r.used = self.used ∧
      r.words.val = lowWords self self.used ++ List.replicate (M.val - self.used.val) 0#u64 ⦄ := by
  unfold low.posint.PosInt.widen low.posint.PosInt.zero low.posint.PosInt.as_words
  step*
  have hs1 : s1.val = lowWords self self.used := by simp [s1_post, lowWords]
  have hl : (lowWords self self.used).length = self.used.val := by
    rw [← hs1]; exact s1_post1
  rw [s_post2, s2_post, hs1, Array.repeat_val]
  simp only [List.setSlice!, List.take_zero, List.nil_append, List.length_replicate, Nat.sub_zero, hl,
    Nat.min_eq_left (show self.used.val ≤ M.val by omega), Nat.zero_add, List.drop_replicate]
  rw [List.take_of_length_le (by omega)]

/-- `sub_mod`: `self - b mod p`, for `self` and `b` below `p`, as wide. -/
theorem sub_mod_spec {N : Usize} (self b p : low.posint.PosInt N) (hk : p.used.val ≤ N.val)
    (hsu : self.used = p.used) (hbu : b.used = p.used)
    (ha : wordsNat (lowWords self p.used) < wordsNat (lowWords p p.used))
    (hb : wordsNat (lowWords b p.used) < wordsNat (lowWords p p.used)) :
    low.posint.PosInt.sub_mod self b p ⦃ r => r.used = p.used ∧
      (wordsNat (lowWords r p.used) : Int) =
        ((wordsNat (lowWords self p.used) : Int) - wordsNat (lowWords b p.used)) %
          wordsNat (lowWords p p.used) ⦄ := by
  unfold low.posint.PosInt.sub_mod low.posint.PosInt.as_mut_words low.posint.PosInt.as_words
    low.posint.PosInt.zero
  step*
  obtain ⟨s, back⟩ := x
  dsimp only at *
  step as ⟨s1, hs1v, hs1l⟩
  step as ⟨s2, hs2v, hs2l⟩
  step as ⟨s3, hs3v, hs3l⟩
  have hs1 : s1.val = lowWords self p.used := by simp [hs1v, lowWords, hsu]
  have hs2 : s2.val = lowWords b p.used := by simp [hs2v, lowWords, hbu]
  have hs3 : s3.val = lowWords p p.used := by simp [hs3v, lowWords]
  step with bignum_modsub_spec s s1 s2 s3 (by rw [hs1l, x_post1, hsu]) (by rw [hs2l, x_post1, hbu])
    (by rw [hs3l, x_post1]) (by rw [hs1, hs3]; exact ha) (by rw [hs2, hs3]; exact hb) as ⟨s4, hs4l, hs4⟩
  obtain ⟨h1, -⟩ := mont_into_post ({ p with words := Array.repeat N 0#u64 } : low.posint.PosInt N) p back
    x_post2 hk s4 (by rw [hs4l, x_post1])
  rw [h1, hs4, hs1, hs2, hs3]

/-- `PosInt::mul`: `a·b`, as wide as both together. -/
theorem posint_mul_spec {N : Usize} (M : Usize) (a b : low.posint.PosInt N) (hNM : N.val + N.val ≤ M.val /- armv7: ∧ M.val ≤ 256 -/)
    (hau : a.used.val ≤ N.val) (hbu : b.used.val ≤ N.val) :
    low.posint.PosInt.mul M a b ⦃ r => r.used.val = a.used.val + b.used.val ∧
      wordsNat (lowWords r r.used) = wordsNat (lowWords a a.used) * wordsNat (lowWords b b.used) ⦄ := by
  unfold low.posint.PosInt.mul low.posint.PosInt.as_mut_words low.posint.PosInt.as_words
    low.posint.PosInt.zero
  step*
  obtain ⟨s, back⟩ := x
  dsimp only at *
  step as ⟨s1, hs1v, hs1l⟩
  step as ⟨s2, hs2v, hs2l⟩
  have hs1 : s1.val = lowWords a a.used := by simp [hs1v, lowWords]
  have hs2 : s2.val = lowWords b b.used := by simp [hs2v, lowWords]
  step with bignum_mul_spec s s1 s2 (by rw [hs1l, hs2l, x_post1, i1_post])
    /- armv7: (by omega) (by omega) (by omega) -/ as ⟨s3, hs3l, hs3⟩
  refine ⟨i1_post, ?_⟩
  obtain ⟨h1, -⟩ := mont_into_post ({ words := Array.repeat M 0#u64, used := i1 } : low.posint.PosInt M)
    ({ words := Array.repeat M 0#u64, used := i1 } : low.posint.PosInt M) back x_post2
      (by show i1.val ≤ M.val; scalar_tac) s3
    (by rw [hs3l, x_post1])
  have ha := wordsNat_lt' (lowWords a a.used)
  have hb := wordsNat_lt' (lowWords b b.used)
  rw [lowWords_length a hau] at ha
  rw [lowWords_length b hbu] at hb
  have hab : wordsNat (lowWords a a.used) * wordsNat (lowWords b b.used) < 2 ^ (64 * s.length) := by
    rw [x_post1, i1_post, mul_add, pow_add]
    exact Nat.mul_lt_mul'' ha hb
  rw [h1, hs3, hs1, hs2, Nat.mod_eq_of_lt hab]

/-- `PosInt::add`: `self + b`, over all of its `N` words, whatever its width. -/
theorem posint_add_spec {N : Usize} (self b : low.posint.PosInt N) (hsu : self.used.val ≤ N.val)
    (hbu : b.used.val ≤ N.val)
    (hlt : wordsNat (lowWords self self.used) + wordsNat (lowWords b b.used) < 2 ^ (64 * N.val)) :
    low.posint.PosInt.add self b ⦃ r =>
      wordsNat r.words.val = wordsNat (lowWords self self.used) + wordsNat (lowWords b b.used) ⦄ := by
  unfold low.posint.PosInt.add low.posint.PosInt.as_words low.posint.PosInt.zero
  step*
  have hsl : s.val.length = N.val := by rw [s_post]; simp
  have hs3l : s3.val.length = N.val := by
    have : s3.length = s.length := __post; simp only [Slice.length] at this; omega
  have hs1 : s1.val = lowWords self self.used := by simp [s1_post, lowWords]
  have hs2 : s2.val = lowWords b b.used := by simp [s2_post, lowWords]
  rw [to_slice_mut_back_post, Array.from_slice_val _ _ hs3l, __post1, hs1, hs2]
  have : s.length = N.val := hsl
  rw [this, Nat.mod_eq_of_lt hlt]

/-- Garner's `h`, as the CRT computes it: `(s₁ - s₂ mod p)·qInv mod p`, by a
Montgomery product whose result is `h`, is RFC 8017's `(s₁ - s₂)·qInv mod p`. -/
theorem garner_h {P s1 s2 qInv d h : Nat} (hP : 0 < P)
    (hd : (d : Int) = ((s1 : Int) - ((s2 % P : Nat) : Int)) % P)
    (hh : h ≡ d * qInv [MOD P]) (hhP : h < P) :
    h = ((((s1 : Int) - s2) * qInv) % (P : Int)).toNat := by
  have hP' : (0 : Int) < P := by exact_mod_cast hP
  have h1 : (h : Int) = ((d : Int) * qInv) % P := by
    have := Nat.mod_eq_of_lt hhP
    rw [← this, hh]; push_cast; rfl
  have hd' : (d : Int) ≡ (s1 : Int) - s2 [ZMOD P] := by
    rw [hd]
    refine (Int.mod_modEq _ _).trans (Int.ModEq.sub_left _ ?_)
    push_cast
    exact Int.mod_modEq _ _
  have h2 : (((s1 : Int) - s2) * qInv) % P = (h : Int) := by
    rw [h1]; exact (hd'.mul_right _).symm
  rw [h2, Int.toNat_natCast]

-- COPY-BEGIN x86_64
/-- IFMA stores the modulus followed by the Montgomery constants R² modulo
the modulus and each factor, in little-endian 64-bit words. -/
def CrtTable (N P Q w : Nat) (table : List U64) : Prop :=
  ∃ n nm pm qm : List U64, table = n ++ nm ++ pm ++ qm ∧ wordsNat n = N ∧
    n.length = 2 * w ∧ nm.length = 2 * w ∧ pm.length = w ∧ qm.length = w ∧
    N % 2 = 1 ∧ 2 ^ (64 * (2 * w - 1)) ≤ N ∧ P * Q = N ∧
    P < 2 ^ (64 * w) ∧ Q < 2 ^ (64 * w) ∧
    wordsNat nm = 2 ^ (128 * (2 * w)) % N ∧
    wordsNat pm = 2 ^ (128 * w) % P ∧ wordsNat qm = 2 ^ (128 * w) % Q

/-- pyca/verified-garbage's CRT values for `key`, which `IfmaCrt::new` sets:
none, `w = 0` (which for 32-word primes and a 64-word modulus means the
CPU lacks IFMA), or, on a CPU whose AVX-512 check passes, the primes' width `w`,
16, 24, or 32 words and half the modulus's; the modulus's words; its and the
primes' big-endian bytes; and
the Montgomery table for the modulus and the primes. -/
def IfmaCrtInv (key : mid.rsa_priv.RsaPrivateKey) : Prop :=
  (key.ifma.w = 0#usize ∧
    (key.p.used.val = 32 → key.public.nInt.used.val = 64 →
      low.x86_64.cpu.HaveAvx512ForRsa.check = ok none)) ∨
    (key.ifma.w = key.p.used ∧ (∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = ok (some t)) ∧
      (key.ifma.w.val = 16 ∨ key.ifma.w.val = 24 ∨ key.ifma.w.val = 32) ∧
      key.public.nInt.used.val = 2 * key.ifma.w.val ∧
      wordsNat (key.ifma.pre.val.take (2 * key.ifma.w.val)) =
        wordsNat (lowWords key.public.nInt key.public.nInt.used) ∧
      beNat (key.ifma.n.val.take (octetLen (wordsNat (lowWords key.public.nInt key.public.nInt.used)))) =
        wordsNat (lowWords key.public.nInt key.public.nInt.used) ∧
      beNat (key.ifma.p.val.take (8 * key.ifma.w.val)) = wordsNat (lowWords key.p key.p.used) ∧
      beNat (key.ifma.q.val.take (8 * key.ifma.w.val)) = wordsNat (lowWords key.q key.p.used) ∧
      CrtTable (wordsNat (lowWords key.public.nInt key.public.nInt.used))
        (wordsNat (lowWords key.p key.p.used)) (wordsNat (lowWords key.q key.p.used))
        key.ifma.w.val (key.ifma.pre.val.take (6 * key.ifma.w.val)))

/-- What `RsaPrivateKey::new` establishes about a key, as its private
operation needs: its public key meets `PubKeyInv` with the modulus `n = p·q`;
the factors `p` and `q`, which it does not require to be prime, are odd, above
one, and as wide, `k` words; their montifiers are `R² mod p` and `R² mod q`,
for `R = 2^(64k)`; `p0` and `q0` are `-p⁻¹` and `-q⁻¹ mod 2^64`; `dp` and `dq`
fit the common width with zero extension; `iqmp` is below `p`; `iqmp_mont` is `iqmp·R mod p`; and
pyca/verified-garbage's CRT values meet `IfmaCrtInv`. -/
-- COPY-END x86_64
-- arm: /-- Public key, factor widths, Montgomery constants and CRT coefficient established by loading. -/
def PrivKeyInv (key : mid.rsa_priv.RsaPrivateKey) : Prop :=
  PubKeyInv key.public ∧ key.q.used = key.p.used ∧ key.p.used.val ≤ 64 ∧ 2 ≤ key.p.used.val ∧
    wordsNat (lowWords key.p key.p.used) % 2 = 1 ∧ wordsNat (lowWords key.q key.p.used) % 2 = 1 ∧
    1 < wordsNat (lowWords key.p key.p.used) ∧ 1 < wordsNat (lowWords key.q key.p.used) ∧
    wordsNat (lowWords key.public.nInt key.public.nInt.used) =
      wordsNat (lowWords key.p key.p.used) * wordsNat (lowWords key.q key.p.used) ∧
    (wordsNat (lowWords key.p key.p.used) * key.p0.val + 1) % 2 ^ 64 = 0 ∧
    (wordsNat (lowWords key.q key.p.used) * key.q0.val + 1) % 2 ^ 64 = 0 ∧
    wordsNat (lowWords key.p_montifier key.p.used) =
      2 ^ (128 * key.p.used.val) % wordsNat (lowWords key.p key.p.used) ∧
    wordsNat (lowWords key.q_montifier key.p.used) =
      2 ^ (128 * key.p.used.val) % wordsNat (lowWords key.q key.p.used) ∧
    key.dp.used.val ≤ 64 ∧ key.dq.used.val ≤ 64 ∧
    wordsNat (lowWords key.iqmp key.p.used) < wordsNat (lowWords key.p key.p.used) ∧
    wordsNat (lowWords key.iqmp_mont key.p.used) =
      wordsNat (lowWords key.iqmp key.p.used) * 2 ^ (64 * key.p.used.val) %
-- COPY-BEGIN x86_64
        wordsNat (lowWords key.p key.p.used) ∧
    ExponentFits key.dp key.p.used ∧ ExponentFits key.dq key.p.used ∧ IfmaCrtInv key
-- COPY-END x86_64
-- arm:         wordsNat (lowWords key.p key.p.used)

/-- RFC 8017's RSASP1, second form, of `c` with `key`'s components. -/
def keyRsasp1 (key : mid.rsa_priv.RsaPrivateKey) (c : Nat) : Nat :=
  rsasp1Crt (wordsNat (lowWords key.p key.p.used)) (wordsNat (lowWords key.q key.p.used))
    (wordsNat (lowWords key.dp key.dp.used)) (wordsNat (lowWords key.dq key.dq.used))
    (wordsNat (lowWords key.iqmp key.p.used)) c

-- COPY-BEGIN x86_64
/-- CRT recombination given both factor exponentiations. -/
theorem crt_spec
-- COPY-END x86_64
-- arm: /-- CRT recombination for 16- and 32-word factors, with the high words cleared. -/
-- arm: theorem crt_spec
    (key : mid.rsa_priv.RsaPrivateKey) (hinv : PrivKeyInv key) (hP : MontProducts key.p.used.val)
-- arm:     (hk : key.p.used.val = 16 ∨ key.p.used.val = 32)
-- COPY-BEGIN x86_64
    (pair : CrtPair key)
-- COPY-END x86_64
    (c : RsaInt) (hcu : c.used.val ≤ 128)
    (hc : wordsNat (lowWords c c.used) < wordsNat (lowWords key.public.nInt key.public.nInt.used)) :
    mid.rsa_priv.RsaPrivateKey.crt key c ⦃ m => m.used = key.public.nInt.used ∧
      wordsNat (lowWords m m.used) = keyRsasp1 key (wordsNat (lowWords c c.used)) ∧
      wordsNat (lowWords m m.used) < wordsNat (lowWords key.public.nInt key.public.nInt.used) ∧
      wordsNat (m.words.val.drop m.used.val) = 0 ⦄ := by
-- COPY-BEGIN x86_64
  obtain ⟨hpub, hqk, hk64, hk2, hpo, hqo, hp1, hq1, hn, hp0, hq0, hpm, hqm, hdp, hdq, hqi, hqim, -⟩ := hinv
-- COPY-END x86_64
-- arm:   obtain ⟨hpub, hqk, hk64, hk2, hpo, hqo, hp1, hq1, hn, hp0, hq0, hpm, hqm, hdp, hdq, hqi, hqim⟩ := hinv
  obtain ⟨hnk2, hnk, -⟩ := hpub
  have hk64' : key.p.used.val ≤ (64#usize : Usize).val := hk64
  have h128 : (128#usize : Usize).val = 128 := rfl
  have hRk : ∀ {N : Usize} (x : low.posint.PosInt N), key.p.used.val ≤ N.val →
      wordsNat (lowWords x key.p.used) < 2 ^ (64 * key.p.used.val) := fun x h => by
    have := wordsNat_lt' (lowWords x key.p.used); rwa [lowWords_length x h] at this
  have hQR := hRk key.q hk64'
  have hPR := hRk key.p hk64'
  have hP0 : 0 < wordsNat (lowWords key.p key.p.used) := by omega
  have hQ0 : 0 < wordsNat (lowWords key.q key.p.used) := by omega
  have hcP : wordsNat (lowWords c c.used) <
      2 ^ (64 * key.p.used.val) * wordsNat (lowWords key.p key.p.used) := by
    rw [hn] at hc
    calc _ < _ := hc
      _ ≤ wordsNat (lowWords key.p key.p.used) * 2 ^ (64 * key.p.used.val) := Nat.mul_le_mul_left _ hQR.le
      _ = _ := mul_comm _ _
  have hcQ : wordsNat (lowWords c c.used) <
      2 ^ (64 * key.p.used.val) * wordsNat (lowWords key.q key.p.used) := by
    rw [hn] at hc
    exact lt_of_lt_of_le hc (Nat.mul_le_mul_right _ hPR.le)
  have hc61 : c.used.val < 2 ^ 61 := by omega
  unfold mid.rsa_priv.RsaPrivateKey.crt low.posint.SecretPosInt.Insts.CoreOpsDerefDerefPosInt.deref
  simp only [bind_ok]
  step with posint_reduce_spec c key.p key.p_montifier (by decide) hP hk2 hk64' (by omega) hcu hc61 hpo hp1
    hpm hcP as ⟨cmp, hcmpu, hcmp⟩
  have hqk' : key.q.used.val = key.p.used.val := by rw [hqk]
  have hPq : MontProducts key.q.used.val := by rw [hqk']; exact hP
-- COPY-BEGIN x86_64
  have hk : 2 ≤ key.p.used.val ∧ key.p.used.val ≤ 64 := ⟨hk2,hk64⟩
  have hkq : 2 ≤ key.q.used.val ∧ key.q.used.val ≤ 64 := by rw [hqk']; exact hk
-- COPY-END x86_64
-- arm:   have hkq : key.q.used.val = 16 ∨ key.q.used.val = 32 := by rw [hqk']; exact hk
  rw [← hqk] at hqo hq1 hqm hQ0 hQR hcQ hq0
  step with posint_reduce_spec c key.q key.q_montifier (by decide) hPq (by omega) (by omega) (by omega) hcu hc61
    hqo hq1 hqm hcQ as ⟨cmq, hcmqu, hcmq⟩
  have hdp' : 64 * key.dp.used.val ≤ Usize.max := by scalar_tac
  have hdq' : 64 * key.dq.used.val ≤ Usize.max := by scalar_tac
  have hxa : ModExpArgs (low.posint.ModExp.mk cmp key.dp key.p key.p_montifier key.p0) :=
    ⟨hP, hk, hk64', hdp, hdp', hpo, hp1, hp0, hpm, by
      show wordsNat (lowWords cmp key.p.used) < _; rw [hcmp]; exact Nat.mod_lt _ hP0⟩
  have hya : ModExpArgs (low.posint.ModExp.mk cmq key.dq key.q key.q_montifier key.q0) :=
    ⟨hPq, hkq, by rw [hqk']; exact hk64', hdq, hdq', hqo, hq1, hq0, hqm, by
      show wordsNat (lowWords cmq key.q.used) < _; rw [hcmq]; exact Nat.mod_lt _ hQ0⟩
-- COPY-BEGIN x86_64
  step with pair cmp cmq hxa hya as ⟨m_1, m_2, hm1, hm2⟩
-- COPY-END x86_64
-- arm:   step with mod_exp_pair_spec _ _ hxa hya as ⟨m_1, m_2, hm1, hm2⟩
  obtain ⟨hm1u, hm1⟩ := hm1
  obtain ⟨hm2u, hm2⟩ := hm2
  simp only at hm1u hm1 hm2u hm2
  rw [hcmp, ← Nat.pow_mod] at hm1
  rw [hcmq, ← Nat.pow_mod] at hm2
  have hm2q : m_2.used.val ≤ 64 := by rw [hm2u, hqk']; exact hk64
  step with widen_spec 128#usize m_2 (by decide) hm2q as ⟨w2, hw2u, hw2⟩
  have hw2l : lowWords w2 w2.used = lowWords m_2 m_2.used := by
    have hl := lowWords_length m_2 hm2q
    have hw : lowWords w2 w2.used = List.take w2.used.val w2.words.val := rfl
    rw [hw, hw2, hw2u, List.take_append_of_le_length hl.symm.le, List.take_of_length_le hl.le]
  have hw2v : wordsNat (lowWords w2 w2.used) =
      wordsNat (lowWords c c.used) ^ wordsNat (lowWords key.dq key.dq.used) %
        wordsNat (lowWords key.q key.q.used) := by rw [hw2l, hm2u]; exact hm2
  have hm2Q : wordsNat (lowWords w2 w2.used) < wordsNat (lowWords key.q key.q.used) := by
    rw [hw2v]; exact Nat.mod_lt _ hQ0
  have hw2u' : w2.used.val ≤ 64 := by rw [hw2u]; exact hm2q
  step with posint_reduce_spec w2 key.p key.p_montifier (by decide) hP hk2 hk64' (by omega) (by omega) (by omega)
    hpo hp1 hpm (by
      calc _ < wordsNat (lowWords key.q key.q.used) := hm2Q
        _ < 2 ^ (64 * key.p.used.val) := by rw [← hqk']; exact hQR
        _ ≤ _ := Nat.le_mul_of_pos_right _ hP0) as ⟨m2p, hm2pu, hm2p⟩
  have hm1P : wordsNat (lowWords m_1 key.p.used) < wordsNat (lowWords key.p key.p.used) := by
    rw [hm1]; exact Nat.mod_lt _ hP0
  have hm2pP : wordsNat (lowWords m2p key.p.used) < wordsNat (lowWords key.p key.p.used) := by
    rw [hm2p]; exact Nat.mod_lt _ hP0
  step with sub_mod_spec m_1 m2p key.p hk64' hm1u hm2pu hm1P hm2pP as ⟨d, hdu, hd⟩
  have hdP : wordsNat (lowWords d key.p.used) < wordsNat (lowWords key.p key.p.used) := by
    have hP' : (0 : Int) < wordsNat (lowWords key.p key.p.used) := by exact_mod_cast hP0
    have := Int.emod_lt_of_pos ((wordsNat (lowWords m_1 key.p.used) : Int) -
      wordsNat (lowWords m2p key.p.used)) hP'
    rw [← hd] at this; exact_mod_cast this
  have hqimP : wordsNat (lowWords key.iqmp_mont key.p.used) < wordsNat (lowWords key.p key.p.used) := by
    rw [hqim]; exact Nat.mod_lt _ hP0
  step with posint_mont_mul_spec d key.iqmp_mont key.p key.p0 hP hk64'
    (mont_args_of d key.iqmp_mont key.p key.p0 hk64' hk2 (by omega) hpo hp0 hdP hqimP) as ⟨h, hhu, hh⟩
  have hhu' : h.used.val ≤ 64 := by rw [hhu]; exact hk64
  have hqu' : key.q.used.val ≤ (64#usize : Usize).val := by rw [hqk']; exact hk64
  step with posint_mul_spec 128#usize key.q h (by decide) hqu' hhu' as ⟨pi8, hpi8u, hpi8⟩
  have hH : wordsNat (lowWords h h.used) < wordsNat (lowWords key.p key.p.used) := by
    rw [hhu]; exact hh.2.1
  have hNv : wordsNat (lowWords key.public.nInt key.public.nInt.used) < 2 ^ (64 * key.public.nInt.used.val) := by
    have := wordsNat_lt' (lowWords key.public.nInt key.public.nInt.used)
    rwa [lowWords_length _ hnk] at this
  have hV : wordsNat (lowWords w2 w2.used) + wordsNat (lowWords pi8 pi8.used) <
      wordsNat (lowWords key.public.nInt key.public.nInt.used) := by
    have hQq : wordsNat (lowWords key.q key.q.used) = wordsNat (lowWords key.q key.p.used) := by rw [hqk]
    rw [hpi8, hn, hQq]
    rw [hQq] at hm2Q
    have h1 : wordsNat (lowWords h h.used) + 1 ≤ wordsNat (lowWords key.p key.p.used) := hH
    calc _ < wordsNat (lowWords key.q key.p.used) + wordsNat (lowWords key.q key.p.used) *
            wordsNat (lowWords h h.used) := Nat.add_lt_add_right hm2Q _
      _ = wordsNat (lowWords key.q key.p.used) * (wordsNat (lowWords h h.used) + 1) := by ring
      _ ≤ wordsNat (lowWords key.q key.p.used) * wordsNat (lowWords key.p key.p.used) :=
          Nat.mul_le_mul_left _ h1
      _ = _ := mul_comm _ _
  have hV' : wordsNat (lowWords w2 w2.used) + wordsNat (lowWords pi8 pi8.used) <
      2 ^ (64 * key.public.nInt.used.val) := lt_trans hV hNv
  step with posint_add_spec w2 pi8 (by omega) (by omega) (lt_of_lt_of_le hV'
    (Nat.pow_le_pow_right (by norm_num) (by omega))) as ⟨m, hm⟩
  step with key_modulus_spec key.public hnk as ⟨n, hn'⟩
  subst hn'
  unfold low.posint.PosInt.expand
  simp only [WP.spec_ok]
  have htake : wordsNat (lowWords ({ m with used := key.public.nInt.used } : RsaInt) key.public.nInt.used) =
      wordsNat (lowWords w2 w2.used) + wordsNat (lowWords pi8 pi8.used) := by
    show wordsNat (List.take _ m.words.val) = _
    rw [wordsNat_take_mod, hm, Nat.mod_eq_of_lt hV']
  refine ⟨trivial, htake.trans ?_, by rw [htake]; exact hV, ?_⟩
  · have hQq : wordsNat (lowWords key.q key.q.used) = wordsNat (lowWords key.q key.p.used) := by rw [hqk]
    have hHv : wordsNat (lowWords h h.used) =
        ((((wordsNat (lowWords c c.used) ^ wordsNat (lowWords key.dp key.dp.used) %
            wordsNat (lowWords key.p key.p.used) : Nat) : Int) -
          (wordsNat (lowWords c c.used) ^ wordsNat (lowWords key.dq key.dq.used) %
            wordsNat (lowWords key.q key.p.used) : Nat)) * wordsNat (lowWords key.iqmp key.p.used) %
          (wordsNat (lowWords key.p key.p.used) : Int)).toNat := by
      apply garner_h hP0 (d := wordsNat (lowWords d key.p.used))
      · rw [hd, hm1, hm2p, hw2v, hQq]
      · have h2 := hh.2.2
        rw [lowWords_length _ hk64', hqim] at h2
        rw [hhu]
        apply mont_cancel (coprime_two_pow_odd hpo (64 * key.p.used.val))
        unfold Nat.ModEq
        rw [h2, Nat.mul_mod_mod, ← mul_assoc]
      · exact hH
    rw [hw2v, hpi8, hHv, hQq]
    rfl
  · have hsplit := wordsNat_take_drop m.words.val key.public.nInt.used.val
    have ht : wordsNat (List.take key.public.nInt.used.val m.words.val) =
        wordsNat (lowWords w2 w2.used) + wordsNat (lowWords pi8 pi8.used) := htake
    rw [hm, ht] at hsplit
    have hpos : 0 < 2 ^ (64 * (List.take key.public.nInt.used.val m.words.val).length) := by positivity
    have h0 : 2 ^ (64 * (List.take key.public.nInt.used.val m.words.val).length) *
        wordsNat (List.drop key.public.nInt.used.val m.words.val) = 0 := by omega
    rcases Nat.mul_eq_zero.mp h0 with h0 | h0
    · omega
    · exact h0

-- COPY-BEGIN x86_64
/-! ## pyca/verified-garbage's CRT -/

/-- VG's `modulusValid` holds for the modulus of a key meeting `PubKeyInv`,
at its length in octets. -/
theorem vg_modulus_valid (N : Nat) (hodd : N % 2 = 1) (hs1 : 1017 ≤ N.size) (hs2 : N.size ≤ 8192) :
    VG.Spec.Rsa.modulusValid N (octetLen N) = true := by
  simp only [VG.Spec.Rsa.modulusValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  refine ⟨⟨⟨hodd, Nat.lt_size.mp (by omega)⟩, Nat.size_le.mp hs2⟩, ?_⟩
  rw [show (256 : Nat) = 2 ^ 8 by rfl, ← pow_mul]
  exact Nat.lt_size.mp (by unfold octetLen; omega)

-- COPY-END x86_64
/-- A number is below `256` to the power of its length in octets. -/
theorem lt_256_octetLen (N : Nat) : N < 256 ^ octetLen N :=
  calc N < 2 ^ N.size := Nat.lt_size_self N
    _ ≤ 2 ^ (8 * octetLen N) := Nat.pow_le_pow_right (by norm_num) (by unfold octetLen; omega)
    _ = 256 ^ octetLen N := by rw [pow_mul]; norm_num

-- COPY-BEGIN x86_64
/-- The arithmetic table supplies the exact words the assembly contract reads. -/
theorem CrtTable.toVg {N P Q w : Nat} {table : List U64} (h : CrtTable N P Q w table)
    (hw : 16 ≤ w) (hw32 : w ≤ 32) :
    VG.Spec.Rsa.privatePrecompute (VG.Spec.Rsa.i2osp N (octetLen N))
        (VG.Spec.Rsa.i2osp P (8 * w)) (VG.Spec.Rsa.i2osp Q (8 * w)) =
      some (table.map (·.bv)) := by
  obtain ⟨n, nm, pm, qm, rfl, hN, hn, hnm, hpm, hqm, hodd, htop, hpq, hP, hQ, hnmv, hpmv, hqmv⟩ := h
  have hNw : N < 2 ^ (64 * (2 * w)) := by have := wordsNat_lt' n; rwa [hn, hN] at this
  have hsz1 := Nat.size_le.mpr hNw
  have hsz2 : 64 * (2 * w - 1) < N.size := Nat.lt_size.mpr htop
  have hk : (octetLen N + 7) / 8 = 2 * w := by unfold octetLen; omega
  have h256 : ∀ x, x < 2 ^ (64 * w) → x < 256 ^ (8 * w) := fun x hx => by
    rwa [show (256 : Nat) = 2 ^ 8 by rfl, ← pow_mul, show 8 * (8 * w) = 64 * w by ring]
  have hpw : VG.Spec.Rsa.primeWords (8 * w) = w := by
    unfold VG.Spec.Rsa.primeWords VG.Spec.Rsa.modulusWords; omega
  unfold VG.Spec.Rsa.privatePrecompute VG.Spec.Rsa.publicPrecompute VG.Spec.Rsa.primeR2
  simp only [vg_os2ip_i2osp _ _ (lt_256_octetLen N), vg_os2ip_i2osp _ _ (h256 P hP),
    vg_os2ip_i2osp _ _ (h256 Q hQ), vg_i2osp_length, hpq, vg_modulus_valid N hodd (by omega) (by omega),
    ↓reduceIte, Option.map_some, hpw, VG.Spec.Rsa.modulusWords, hk, List.map_append, Option.some.injEq]
  have e1 := vg_toWords_wordsNat n
  have e2 := vg_toWords_wordsNat nm
  have e3 := vg_toWords_wordsNat pm
  have e4 := vg_toWords_wordsNat qm
  rw [hN, hn] at e1
  rw [hnmv, hnm] at e2
  rw [hpmv, hpm] at e3
  rw [hqmv, hqm] at e4
  rw [e1, e2, e3, e4]

/-- VG's RSADP and RSASP1 by the CRT, of octets that encode a key's
components and an input below its modulus, is RFC 8017's `rsasp1Crt`. -/
theorem vg_private_crt (N k P Q DP DQ QINV C w : Nat) (hmv : VG.Spec.Rsa.modulusValid N k = true)
    (hNk : N < 256 ^ k) (hP : P < 256 ^ (8 * w)) (hQ : Q < 256 ^ (8 * w)) (hn : N = P * Q) (hqi : QINV < P)
    (hc : C < N) (xB dPB dQB qInvB : List U8) (hx : beNat xB = C) (hdp : beNat dPB = DP)
    (hdq : beNat dQB = DQ) (hqinv : beNat qInvB = QINV) :
    VG.Spec.Rsa.privateCrt (VG.Spec.Rsa.i2osp N k) (xB.map (·.bv)) (VG.Spec.Rsa.i2osp P (8 * w))
        (VG.Spec.Rsa.i2osp Q (8 * w)) (dPB.map (·.bv)) (dQB.map (·.bv)) (qInvB.map (·.bv)) =
      some (VG.Spec.Rsa.i2osp (rsasp1Crt P Q DP DQ QINV C) k) := by
  subst hn
  simp only [VG.Spec.Rsa.privateCrt, VG.Spec.Rsa.decryptCrt, rsasp1Crt, vg_os2ip_i2osp _ _ hNk,
    vg_os2ip_i2osp _ _ hP, vg_os2ip_i2osp _ _ hQ, vg_os2ip_map_bv, hx, hdp, hdq, hqinv, vg_i2osp_length,
    hmv, hc, hqi, and_self, ↓reduceIte, Option.map_some, vg_powMod]

-- COPY-END x86_64
/-- RSASP1 by the CRT is below `p·q`. -/
theorem rsasp1Crt_lt (P Q DP DQ QINV C : Nat) (hP : 0 < P) (hQ : 0 < Q) :
    rsasp1Crt P Q DP DQ QINV C < P * Q := by
  unfold rsasp1Crt
  simp only
  have hP' : (0 : Int) < P := by exact_mod_cast hP
  generalize (((C ^ DP % P : Nat) : Int) - (C ^ DQ % Q : Nat)) * QINV = d
  have h1 := Int.emod_lt_of_pos d hP'
  have h0 := Int.emod_nonneg d (by omega : (P : Int) ≠ 0)
  generalize d % (P : Int) = r at h0 h1 ⊢
  have hh : r.toNat + 1 ≤ P := by omega
  have h2 : C ^ DQ % Q + 1 ≤ Q := Nat.mod_lt _ hQ
  nlinarith

-- COPY-BEGIN x86_64
/-- The CRT by pyca/verified-garbage's IFMA routine, where `IfmaCrt::new` set
it up: RSASP1 of `c`, below `n` and zero above its width, at `n`'s width. -/
theorem crt_ifma_spec (key : mid.rsa_priv.RsaPrivateKey) (hinv : PrivKeyInv key) (hw : key.ifma.w ≠ 0#usize)
    (c : RsaInt) (hcz : wordsNat (c.words.val.drop c.used.val) = 0)
    (hc : wordsNat (lowWords c c.used) < wordsNat (lowWords key.public.nInt key.public.nInt.used)) :
    mid.rsa_priv.RsaPrivateKey.crt_ifma key c ⦃ r => match r with
      | .Ok m => m.used = key.public.nInt.used ∧ wordsNat m.words.val = keyRsasp1 key (wordsNat (lowWords c c.used))
      | .Err _ => False ⦄ := by
  have hpub := hinv.1
  obtain ⟨-, hqk, hk64, hk2, hpo, hqo, hp1, hq1, hn, hp0, hq0, hpm, hqm, hdp, hdq, hqi, hqim, ⟨-, hdpw⟩, ⟨-, hdqw⟩, hifma⟩ := hinv
  rcases hifma with hw0 | ⟨hwp, ⟨t, ht⟩, hw3, hnw, hpre, hnb, hpw, hqw, hvg⟩
  · exact absurd hw0.1 hw
  have hpub' := hpub
  obtain ⟨hnk2, hnk, hodd, -, -, -, -, hs1, hs2, htop, -⟩ := hpub'
  unfold mid.rsa_priv.RsaPrivateKey.crt_ifma mid.rsa_priv.RsaPrivateKey.modulus_len_bytes
    low.posint.SecretPosInt.Insts.CoreOpsDerefDerefPosInt.deref low.posint.PosInt.as_words
  step with modulus_len_bytes_spec key.public hpub as ⟨k, hkv⟩
  have hwv : key.ifma.w.val = key.p.used.val := by rw [hwp]
  -- The modulus `N` of `2w` words and `k` bytes.
  generalize hN : wordsNat (lowWords key.public.nInt key.public.nInt.used) = N at *
  have hNw : N < 2 ^ (64 * key.public.nInt.used.val) := by
    have := wordsNat_lt' (lowWords key.public.nInt key.public.nInt.used); rwa [lowWords_length _ hnk, hN] at this
  have hsz1 := Nat.size_le.mpr hNw
  have hsz2 := Nat.lt_size.mpr htop
  have hk8 : 8 * key.p.used.val < k.val := by rw [hkv, octetLen]; omega
  have hk512 : k.val ≤ 512 := by rw [hkv, octetLen]; omega
  have hNk : N < 256 ^ k.val := by rw [hkv]; exact lt_256_octetLen N
  step*
  have hpl : p_len.val = 8 * key.p.used.val := by rw [p_len_post, Slice.len_val, s_post1]; ring
  have h64 : (64#usize : Usize).val = 64 := rfl
  step with to_bytes_fixed_spec c s1 (by rw [s1_post1]; scalar_tac) as ⟨s2, hs2l, hs2v⟩
  step*
  step with to_bytes_fixed_spec key.dp s3 (by rw [s3_post1, hpl, h64]; omega) as ⟨s4, hs4l, hs4v⟩
  step*
  step with to_bytes_fixed_spec key.dq s5 (by rw [s5_post1, hpl, h64]; omega) as ⟨s6, hs6l, hs6v⟩
  step*
  step with to_bytes_fixed_spec key.iqmp s7 (by rw [s7_post1, hpl, h64]; omega) as ⟨s8, hs8l, hs8v⟩
  step as ⟨s9, back9, hs9, hs9l, hs9b⟩
  have l1024 : ∀ a : Std.Array U8 1024#usize, a.to_slice.length = 1024 := fun a => by simp
  have l512 : ∀ a : Std.Array U8 512#usize, a.to_slice.length = 512 := fun a => by simp
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := k }
    (index_mut_back s2).to_slice (by rw [l1024]; scalar_tac) as ⟨s10, hs10, hs10l⟩
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := p_len }
    (index_mut_back1 s4).to_slice (by rw [l512]; scalar_tac) as ⟨s11, hs11, hs11l⟩
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := p_len }
    (index_mut_back2 s6).to_slice (by rw [l512]; scalar_tac) as ⟨s12, hs12, hs12l⟩
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := p_len }
    (index_mut_back3 s8).to_slice (by rw [l512]; scalar_tac) as ⟨s13, hs13, hs13l⟩
  -- The bytes the routine reads from each buffer are those written to it.
  have hback : ∀ {n : Usize} (back : Slice U8 → Std.Array U8 n) (s' : Slice U8) (len : Nat),
      (∀ s'', (back s'').val = (Array.repeat n 0#u8).val.setSlice! 0 s''.val) → s'.length = len →
      len ≤ n.val → List.slice 0 len (back s').val = s'.val := by
    intro n back s' len hb hl hn
    have hr : (Array.repeat n 0#u8).val.length = n.val := by rw [Array.repeat_val, List.length_replicate]
    have := take_setSlice! (Array.repeat n 0#u8).val s'.val 0 (by simp only [Slice.length] at hl; omega)
    rw [List.take_zero, List.nil_append, zero_add] at this
    rw [hb, List.slice, Nat.sub_zero, List.drop_zero, ← hl, this]
  have hcw : wordsNat c.words.val = wordsNat (lowWords c c.used) := by
    rw [wordsNat_take_drop c.words.val c.used, hcz, Nat.mul_zero, Nat.add_zero]; rfl
  have h256 : ∀ x, 256 ^ (8 * x) = 2 ^ (64 * x) := fun x => by
    rw [show (256 : Nat) = 2 ^ 8 by rfl, ← pow_mul]; ring_nf
  have hx : beNat s10.val = wordsNat (lowWords c c.used) := by
    rw [hs10, Array.val_to_slice, hback index_mut_back s2 k.val s1_post2 (by rw [hs2l, s1_post1]) (by simp; omega),
      hs2v, hcw, s1_post1, Nat.mod_eq_of_lt (lt_trans hc hNk)]
  have hdpv : beNat s11.val = wordsNat (lowWords key.dp key.dp.used) := by
    rw [hs11, Array.val_to_slice,
      hback index_mut_back1 s4 p_len.val s3_post2 (by rw [hs4l, s3_post1]) (by simp; omega), hs4v, s3_post1,
      hpl, h256, ← wordsNat_take_mod]
    exact hdpw
  have hdqv : beNat s12.val = wordsNat (lowWords key.dq key.dq.used) := by
    rw [hs12, Array.val_to_slice,
      hback index_mut_back2 s6 p_len.val s5_post2 (by rw [hs6l, s5_post1]) (by simp; omega), hs6v, s5_post1,
      hpl, h256, ← wordsNat_take_mod]
    exact hdqw
  have hqiv : beNat s13.val = wordsNat (lowWords key.iqmp key.p.used) := by
    rw [hs13, Array.val_to_slice,
      hback index_mut_back3 s8 p_len.val s7_post2 (by rw [hs8l, s7_post1]) (by simp; omega), hs8v, s7_post1,
      hpl, h256, ← wordsNat_take_mod]
    rfl
  -- pyca/verified-garbage's preconditions, and its result.
  have hw' : 1 ≤ key.ifma.w.val ∧ key.ifma.w.val ≤ 32 := by omega
  have hk' : VG.Spec.Rsa.lenValid (((wordsNat (key.ifma.pre.val.take (2 * key.ifma.w.val))).size + 7) / 8) := by
    rw [hpre]; unfold VG.Spec.Rsa.lenValid; omega
  have hout : s9.length = ((wordsNat (key.ifma.pre.val.take (2 * key.ifma.w.val))).size + 7) / 8 := by
    rw [hpre, hs9l, hkv]; rfl
  -- The stored bytes, as VG's binding takes them.
  have bytes : ∀ (l : List U8) (k N : Nat), k ≤ l.length → beNat (l.take k) = N →
      (l.take k).map (·.bv) = VG.Spec.Rsa.i2osp N k := fun l k N hl h => by
    rw [← h, ← vg_i2osp_beNat, List.length_take, Nat.min_eq_left hl]
  rw [← hkv] at hnb
  replace hnb := bytes _ _ _ (hk512.trans_eq key.ifma.n.property.symm) hnb
  replace hpw := bytes _ _ _ (by rw [show key.ifma.p.val.length = 256 from key.ifma.p.property]; omega) hpw
  replace hqw := bytes _ _ _ (by rw [show key.ifma.q.val.length = 256 from key.ifma.q.property]; omega) hqw
  step with ifma_crt_spec key.ifma s9 s10 s11 s12 s13 t ht hw' hk' hout (by rw [hs9l]; exact hk512) (by rw [hs10l, hs9l])
    (by rw [hs9l, hwv]; omega) (by rw [hs11l, hpl, hwv]) (by rw [hs12l, hpl, hwv]) (by rw [hs13l, hpl, hwv])
    (by rw [hs9l, hnb, hpw, hqw, hkv]; exact hvg.toVg (by omega) (by omega)) as ⟨b, s14, hW⟩
  have hPw : wordsNat (lowWords key.p key.p.used) < 256 ^ (8 * key.ifma.w.val) := by
    rw [h256, hwv]; have := wordsNat_lt' (lowWords key.p key.p.used); rwa [lowWords_length _ (by omega)] at this
  have hQw : wordsNat (lowWords key.q key.p.used) < 256 ^ (8 * key.ifma.w.val) := by
    rw [h256, hwv]; have := wordsNat_lt' (lowWords key.q key.p.used); rwa [lowWords_length _ (by omega)] at this
  rw [hs9l, hnb, hpw, hqw,
    vg_private_crt N k.val _ _ _ _ _ _ _ (by rw [hkv]; exact vg_modulus_valid N hodd hs1 hs2) hNk hPw hQw hn hqi
      hc s10.val s11.val s12.val s13.val hx hdpv hdqv hqiv] at hW
  obtain ⟨rfl, hs14⟩ := hW
  simp only [↓reduceIte]
  have hS : keyRsasp1 key (wordsNat (lowWords c c.used)) < N := by
    rw [hn]; exact rsasp1Crt_lt _ _ _ _ _ _ (by omega) (by omega)
  have hs14l : s14.val.length = k.val := by
    have := congrArg List.length hs14; rwa [List.length_map, vg_i2osp_length] at this
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := k }
    (back9 s14).to_slice (by rw [l1024]; scalar_tac) as ⟨s15, hs15, hs15l⟩
  have hs15v : beNat s15.val = keyRsasp1 key (wordsNat (lowWords c c.used)) := by
    rw [hs15, Array.val_to_slice, hback back9 s14 k.val hs9b hs14l (by simp; omega), ← vg_os2ip_map_bv, hs14]
    exact vg_os2ip_i2osp _ _ (lt_trans hS hNk)
  apply WP.spec_mono (from_secret_bytes_spec s15 (by rw [hs15l]; omega))
  rintro r ⟨m, rfl, hmu, hmv'⟩
  refine ⟨?_, by rw [hmv', hs15v]⟩
  rw [UScalar.eq_equiv, hmu, hs15l, hkv, octetLen]
  omega

-- COPY-END x86_64
theorem equals_spec {N : Usize} (x y : low.posint.PosInt N) (hx : x.used.val ≤ N.val) (hy : y.used.val ≤ N.val) :
    low.posint.PosInt.equals x y ⦃ r =>
      r.val = if wordsNat (lowWords x x.used) = wordsNat (lowWords y y.used) then 1 else 0 ⦄ := by
  unfold low.posint.PosInt.equals low.posint.PosInt.as_words
-- COPY-BEGIN not-armv7
  step*
-- COPY-END not-armv7
-- armv7:   step as ⟨s, s_post⟩
-- armv7:   step as ⟨s1, s1_post⟩
-- armv7:   step with bignum_eq_any_spec s s1 as ⟨b, b_post⟩
  have hs : s.val = lowWords x x.used := by simp [lowWords, s_post]
  have hs1 : s1.val = lowWords y y.used := by simp [lowWords, s1_post]
  have hc : (core.convert.num.FromU64Bool.from b).val = b.toNat := by cases b <;> rfl
  rw [hc, b_post, hs, hs1]
  split <;> simp_all

/-- What `private_op` returns for `c`: refusing with `WrongLength` a `c` not
below `n`, and otherwise RSASP1 of `c`, at `n`'s width, which raised to `e`
modulo `n` is `c`, or refusing with `Fault` where it is not. -/
def PrivateOpResult (key : mid.rsa_priv.RsaPrivateKey) (c : RsaInt) :
    core.result.Result RsaInt error.Error → Prop
  | .Ok s => wordsNat (lowWords c c.used) < wordsNat (lowWords key.public.nInt key.public.nInt.used) ∧
      s.used = key.public.nInt.used ∧
      wordsNat (lowWords s s.used) = keyRsasp1 key (wordsNat (lowWords c c.used)) ∧
      keyRsasp1 key (wordsNat (lowWords c c.used)) ^ key.public.e.val %
        wordsNat (lowWords key.public.nInt key.public.nInt.used) = wordsNat (lowWords c c.used)
  | .Err e => (e = .WrongLength ∧
        wordsNat (lowWords key.public.nInt key.public.nInt.used) ≤ wordsNat (lowWords c c.used)) ∨
      (e = .Fault ∧ wordsNat (lowWords c c.used) < wordsNat (lowWords key.public.nInt key.public.nInt.used) ∧
        keyRsasp1 key (wordsNat (lowWords c c.used)) ^ key.public.e.val %
          wordsNat (lowWords key.public.nInt key.public.nInt.used) ≠ wordsNat (lowWords c c.used))

/-- `private_op`'s fault check of `m`, RSASP1 of `c` at `n`'s width: `m`, if
raised to `e` modulo `n` it is `c`, and `Fault` otherwise. -/
theorem fault_check_spec (key : mid.rsa_priv.RsaPrivateKey) (hinv : PrivKeyInv key)
    (hPn : MontProducts key.public.nInt.used.val) (hifma : IfmaCheckReturns) (c : RsaInt) (hcu : c.used.val ≤ 128)
    (hlt : wordsNat (lowWords c c.used) < wordsNat (lowWords key.public.nInt key.public.nInt.used)) (m : RsaInt)
    (hmu : m.used = key.public.nInt.used) (hmv : wordsNat (lowWords m m.used) = keyRsasp1 key (wordsNat (lowWords c c.used)))
    (hmz : wordsNat (m.words.val.drop m.used.val) = 0) :
    (do
      let pi ← low.posint.PosInt.Insts.CoreCloneClone.clone m
      let r ← mid.rsa_pub.RsaPublicKey.public_op key.public pi
      match r with
      | core.result.Result.Ok c2 => do
        let b2 ← low.posint.PosInt.equals c2 c
        let b3 ← low.ct.into_public b2
        if b3 = 1#u64 then ok (core.result.Result.Ok m) else ok (core.result.Result.Err error.Error.Fault)
      | core.result.Result.Err _ => ok (core.result.Result.Err error.Error.Fault)) ⦃ r =>
        PrivateOpResult key c r ⦄ := by
  have hpub := hinv.1
  obtain ⟨⟨hnk2, hnk, -⟩, -, -, -, -, -, hp1, hq1, hn, -⟩ := hinv
  have hS : keyRsasp1 key (wordsNat (lowWords c c.used)) < wordsNat (lowWords key.public.nInt key.public.nInt.used) := by
    rw [hn]; exact rsasp1Crt_lt _ _ _ _ _ _ (by omega) (by omega)
  step with clone_spec as ⟨pi, hpi⟩
  subst hpi
  step with public_op_spec key.public hpub hPn hifma pi (by rw [hmu]; exact hnk) hmz as ⟨r, hr⟩
  split
  · rename_i c2
    obtain ⟨-, hc2u, hc2v⟩ := hr
    step with equals_spec c2 c (by rw [hc2u]; exact hnk) hcu as ⟨b2, hb2⟩
    unfold low.ct.into_public
    simp only [bind_ok]
    have hc2 : wordsNat (lowWords c2 c2.used) = keyRsasp1 key (wordsNat (lowWords c c.used)) ^
        key.public.e.val % wordsNat (lowWords key.public.nInt key.public.nInt.used) := by
      rw [hc2u, hc2v, ← hmv, hmu]
    split
    · rename_i heq
      have heq : wordsNat (lowWords c2 c2.used) = wordsNat (lowWords c c.used) := by
        by_contra hne
        have : b2.val = 0 := by rw [hb2, ite_eq_right hne]
        rw [heq] at this; simp at this
      rw [hc2] at heq
      simp only [WP.spec_ok]
      exact ⟨hlt, hmu, hmv, heq⟩
    · rename_i hne
      have hne : wordsNat (lowWords c2 c2.used) ≠ wordsNat (lowWords c c.used) := by
        intro heq
        exact hne (UScalar.eq_of_val_eq (by rw [hb2, ite_eq_left heq]; rfl))
      rw [hc2] at hne
      simp only [WP.spec_ok]
      exact Or.inr ⟨rfl, hlt, hne⟩
  · exfalso
    rw [hmv] at hr
    omega

/-- Checked RSASP1 by the CRT at the supported factor widths.
`private_op` refuses with `WrongLength` a `c` not below `n`, and otherwise
returns RSASP1 of `c`, `s` with `s^e mod n = c`, or refuses with `Fault` where
`s^e mod n ≠ c`. A valid key rules that out and a fault does not: two primes,
dP and dQ inverting e modulo p - 1 and q - 1, and qInv inverting q modulo p.
`PrivKeyInv` states none of those relations. `new` checks all but primality,
so a key it accepts with composite factors can still refuse some `c`. -/
-- COPY-BEGIN x86_64
theorem private_op_of_pair
    (hifma : IfmaCheckReturns) (key : mid.rsa_priv.RsaPrivateKey) (hinv : PrivKeyInv key)
    (pair : key.ifma.w = 0#usize → CrtPair key)
    (hPn : MontProducts key.public.nInt.used.val)
    (hcrt : key.ifma.w = 0#usize → MontProducts key.p.used.val)
    (c : RsaInt) (hcu : c.used.val ≤ 128) (hcz : wordsNat (c.words.val.drop c.used.val) = 0) :
-- COPY-END x86_64
-- arm: theorem private_op_spec /- armv7: (hc : ∃ t, low.arm.cpu.HaveNeon.check = ok t) -/ (key : mid.rsa_priv.RsaPrivateKey) (hinv : PrivKeyInv key)
-- arm:     (hk : key.p.used.val = 16 ∨ key.p.used.val = 32)
-- arm:     (c : RsaInt) (hcu : c.used.val ≤ 128) :
    mid.rsa_priv.RsaPrivateKey.private_op key c ⦃ r => PrivateOpResult key c r ⦄ := by
  obtain ⟨hnk2, hnk, -⟩ := hinv.1
  unfold mid.rsa_priv.RsaPrivateKey.private_op
  step with key_modulus_spec key.public hnk as ⟨n, hn⟩
  subst hn
  step with less_than_spec c key.public.nInt hcu hnk as ⟨b, hb⟩
  split
  · rename_i hge
    have hge : wordsNat (lowWords key.public.nInt key.public.nInt.used) ≤ wordsNat (lowWords c c.used) := by
      by_contra hc
      have : b = 1#u64 := UScalar.eq_of_val_eq (by rw [hb, ite_eq_left (by omega)]; rfl)
      simp [this] at hge
    simp only [WP.spec_ok]
    exact Or.inl ⟨rfl, hge⟩
  · rename_i hlt
    have hlt : wordsNat (lowWords c c.used) < wordsNat (lowWords key.public.nInt key.public.nInt.used) := by
      by_contra hc
      have : b = 0#u64 := UScalar.eq_of_val_eq (by rw [hb, ite_eq_right hc]; rfl)
      revert hlt; rw [this]; decide
-- arm:     step with crt_spec key hinv (mont_products _) hk c hcu hlt as ⟨m, hmu, hmv, _, hmz⟩
-- arm:     exact fault_check_spec key hinv (mont_products _) c hcu hlt m hmu hmv hmz
-- COPY-BEGIN x86_64
    unfold low.x86_64.rsa_ifma.IfmaCrt.runs
    by_cases hw : key.ifma.w = 0#usize
    · simp only [hw, bne_self_eq_false, bind_ok, Bool.false_eq_true, ↓reduceIte]
      step with crt_spec key hinv (hcrt hw) (pair hw) c hcu hlt as ⟨m, hmu, hmv, _, hmz⟩
      exact fault_check_spec key hinv hPn hifma c hcu hlt m hmu hmv hmz
    · simp only [bind_ok]
      rw [ite_eq_left (by simpa [bne_iff_ne] using hw)]
      step with crt_ifma_spec key hinv hw c hcz hlt as ⟨r, hr⟩
      cases r with
      | Err e => exact hr.elim
      | Ok m =>
      obtain ⟨hmu, hmv⟩ := hr
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      have hmR : wordsNat m.words.val < 2 ^ (64 * m.used.val) := by
        rw [hmv, hmu]
        have := wordsNat_lt' (lowWords key.public.nInt key.public.nInt.used)
        rw [lowWords_length _ hnk] at this
        refine lt_trans ?_ this
        obtain ⟨-, -, -, -, -, -, hp1, hq1, hn, -⟩ := hinv
        rw [hn]
        exact rsasp1Crt_lt _ _ _ _ _ _ (by omega) (by omega)
      have hml : wordsNat (lowWords m m.used) = wordsNat m.words.val := by
        rw [lowWords, wordsNat_take_mod, Nat.mod_eq_of_lt hmR]
      have hmz : wordsNat (m.words.val.drop m.used.val) = 0 := by
        have hsplit := wordsNat_take_drop m.words.val m.used.val
        rw [show wordsNat (List.take m.used.val m.words.val) = wordsNat m.words.val from hml] at hsplit
        have hpos : 0 < 2 ^ (64 * (List.take m.used.val m.words.val).length) := by positivity
        rcases Nat.mul_eq_zero.mp (show 2 ^ (64 * (List.take m.used.val m.words.val).length) *
          wordsNat (List.drop m.used.val m.words.val) = 0 by omega) with h0 | h0
        · omega
        · exact h0
      exact fault_check_spec key hinv hPn hifma c hcu hlt m hmu (hml.trans hmv) hmz

/-- Checked CRT with the products for the selected CPU tier. -/
theorem private_op_spec (havx : ∃ t, low.x86_64.cpu.HaveAvx2.check = ok t)
    (adx : Option low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok adx)
    (hifma : IfmaCheckReturns) (key : mid.rsa_priv.RsaPrivateKey) (hinv : PrivKeyInv key)
    (hPn : MontProducts key.public.nInt.used.val)
    (hcrt : key.ifma.w = 0#usize → CrtProducts adx key.p.used.val)
    (c : RsaInt) (hcu : c.used.val ≤ 128) (hcz : wordsNat (c.words.val.drop c.used.val) = 0) :
    mid.rsa_priv.RsaPrivateKey.private_op key c ⦃ r => PrivateOpResult key c r ⦄ := by
  refine private_op_of_pair hifma key hinv ?_ hPn (fun hw => (hcrt hw).1) c hcu hcz
  obtain ⟨-, hq, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, dp, dq, -⟩ := hinv
  intro hw a b x y hx hy
  exact mod_exp_pair_spec havx adx hadx x y hx hy dp
    (by change ExponentFits key.dq key.q.used; rw [hq]; exact dq) (hcrt hw) hq

/-- RSA-2048 on AVX2 without BMI2 and ADX, through both RSAZ exponentiations. -/
theorem private_op_rsaz_spec (t : low.x86_64.cpu.HaveAvx2)
    (havx : low.x86_64.cpu.HaveAvx2.check = ok (some t))
    (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok none)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (hifma : IfmaCheckReturns) (key : mid.rsa_priv.RsaPrivateKey) (hinv : PrivKeyInv key)
    (hk : key.p.used.val = 16) (c : RsaInt) (hcu : c.used.val ≤ 128)
    (hcz : wordsNat (c.words.val.drop c.used.val) = 0) :
    mid.rsa_priv.RsaPrivateKey.private_op key c ⦃ r => PrivateOpResult key c r ⦄ := by
  refine private_op_of_pair hifma key hinv ?_ (mont_products none hadx (by simp))
    (fun _ => mont_products none hadx (by simp)) c hcu hcz
  obtain ⟨-, hq, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, dp, dq, -⟩ := hinv
  rw [hk] at dp dq
  intro _ a b x y hx hy
  unfold low.posint.PosInt.mod_exp_pair
  step with rsaz_dispatch_spec t havx hadx hmcdt x hx hk dp as ⟨r,hr⟩
  step with rsaz_dispatch_spec t havx hadx hmcdt y hy (by change key.q.used.val = 16; rw [hq,hk]) dq
    as ⟨s,hs⟩
  exact ⟨hr,hs⟩

/-- `private_op_spec` for RSA-2048, primes of 16 words and a modulus of 32,
with BMI2 and ADX, by the proven Montgomery CRT. -/
theorem private_op_rsa2048_spec (havx : ∃ t, low.x86_64.cpu.HaveAvx2.check = ok t)
    (t : low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok (some t))
    (hifma : IfmaCheckReturns) (key : mid.rsa_priv.RsaPrivateKey) (hinv : PrivKeyInv key)
    (hk : key.p.used.val = 16) (hn : key.public.nInt.used.val = 32)
    (c : RsaInt) (hcu : c.used.val ≤ 128) (hcz : wordsNat (c.words.val.drop c.used.val) = 0) :
    mid.rsa_priv.RsaPrivateKey.private_op key c ⦃ r => PrivateOpResult key c r ⦄ :=
  private_op_spec havx (some t) hadx hifma key hinv (karatsuba_products (some t) hadx rfl (Or.inr hn))
    (fun _ => karatsuba_crt t hadx (Or.inl hk)) c hcu hcz

/-- RSA-3072 with BMI2 and ADX uses fused windows for each 24-word factor. -/
theorem private_op_rsa3072_spec (havx : ∃ t, low.x86_64.cpu.HaveAvx2.check = ok t)
    (t : low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok (some t))
    (hl : LinuxBuild)
    (hbmi1 : ∃ t, low.x86_64.cpu.HaveBmi1Bmi2Adx.check = ok t)
    (hifma : IfmaCheckReturns) (key : mid.rsa_priv.RsaPrivateKey) (hinv : PrivKeyInv key)
    (hk : key.p.used.val = 24) (_hn : key.public.nInt.used.val = 48)
    (_hplain : key.ifma.w = 0#usize)
    (c : RsaInt) (hcu : c.used.val ≤ 128) (hcz : wordsNat (c.words.val.drop c.used.val) = 0) :
    mid.rsa_priv.RsaPrivateKey.private_op key c ⦃ r => PrivateOpResult key c r ⦄ :=
  private_op_spec havx (some t) hadx hifma key hinv (mont_products (some t) hadx (fun _ => hl))
    (fun _ => crt_products (some t) hadx (fun _ => hl) hbmi1 (by omega)) c hcu hcz

/-- Without BMI2 and ADX, both 24-word exponentiations use bn_power5. -/
theorem private_op_fallback_spec (havx : ∃ t, low.x86_64.cpu.HaveAvx2.check = ok t)
    (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok none)
    (hbmi1 : ∃ t, low.x86_64.cpu.HaveBmi1Bmi2Adx.check = ok t)
    (hifma : IfmaCheckReturns) (key : mid.rsa_priv.RsaPrivateKey) (hinv : PrivKeyInv key)
    (hk : key.p.used.val = 24) (_hn : key.public.nInt.used.val = 48)
    (_hplain : key.ifma.w = 0#usize)
    (c : RsaInt) (hcu : c.used.val ≤ 128) (hcz : wordsNat (c.words.val.drop c.used.val) = 0) :
    mid.rsa_priv.RsaPrivateKey.private_op key c ⦃ r => PrivateOpResult key c r ⦄ :=
  private_op_spec havx none hadx hifma key hinv (mont_products none hadx (by simp))
    (fun _ => crt_products none hadx (by simp) hbmi1 (by omega)) c hcu hcz

/-- A 17-word factor occupies the active prefix of a 20-word row. -/
theorem private_op_padded_spec (havx : ∃ t, low.x86_64.cpu.HaveAvx2.check = ok t)
    (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok none)
    (hifma : IfmaCheckReturns) (key : mid.rsa_priv.RsaPrivateKey) (hinv : PrivKeyInv key)
    (hk : key.p.used.val = 17) (_hn : key.public.nInt.used.val = 34)
    (_hplain : key.ifma.w = 0#usize)
    (c : RsaInt) (hcu : c.used.val ≤ 128) (hcz : wordsNat (c.words.val.drop c.used.val) = 0) :
    mid.rsa_priv.RsaPrivateKey.private_op key c ⦃ r => PrivateOpResult key c r ⦄ :=
  private_op_spec havx none hadx hifma key hinv (mont_products none hadx (by simp))
    (fun _ => ⟨mont_products none hadx (by simp), fun h => by omega, by omega⟩) c hcu hcz

/-- RSA-4096 with 32-word primes on BMI2 and ADX. The 64-word fault check
uses the Linux Montgomery proofs. -/
theorem private_op_rsa4096_spec (havx : ∃ t, low.x86_64.cpu.HaveAvx2.check = ok t)
    (t : low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok (some t))
    (hlinux : LinuxBuild) (hifma : IfmaCheckReturns) (key : mid.rsa_priv.RsaPrivateKey) (hinv : PrivKeyInv key)
    (hk : key.p.used.val = 32) (hn : key.public.nInt.used.val = 64)
    (c : RsaInt) (hcu : c.used.val ≤ 128) (hcz : wordsNat (c.words.val.drop c.used.val) = 0) :
    mid.rsa_priv.RsaPrivateKey.private_op key c ⦃ r => PrivateOpResult key c r ⦄ :=
  private_op_spec havx (some t) hadx hifma key hinv (mont_products (some t) hadx (fun _ => hlinux))
    (fun _ => karatsuba_crt t hadx (Or.inr hk)) c hcu hcz

-- COPY-END x86_64
end rind.x86_64
