module
public import Rind.X86_64.RsazWindow
@[expose] public section

open Aeneas Aeneas.Std Result rind.spec rind.spec.rsa
open rind.x86_64.rsa.low.x86_64.rsaz rind.x86_64.rsazBinding

namespace rind.x86_64.rsaz
set_option exponentiation.threshold 4200
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

variable {f : Routines} {m x : Nat}

theorem one_spec : ONE ⦃ a => Valid a ∧ value a = 1 ⦄ := by
  unfold ONE limb
  step as ⟨a,ha⟩
  subst a
  unfold Valid Padded
  decide

theorem two80_spec : TWO80 ⦃ a => Valid a ∧ value a = 2^80 ⦄ := by
  unfold TWO80 limb
  step as ⟨i,hi,_⟩
  have : i = 4194304#u64 := UScalar.eq_of_val_eq (by rw [hi]; simp [U64.size, U64.numBits, Nat.shiftLeft_eq])
  subst i
  step as ⟨a,ha⟩
  subst a
  unfold Valid Padded
  decide

theorem loose {a : Red} (h : ∀ k < 36, (digit a k).toNat ≤ 536870911)
    (p : Padded a) : Valid a :=
  ⟨fun k hk => (h k hk).trans (by decide),p⟩

theorem modulus_of_norm {a : Red} (t : Token) (n0 : U64) (eq : value a = m)
    (bound : ∀ k < 36, (digit a k).toNat ≤ 536870911) (pad : Padded a)
    (word : (digit a 0).toNat = m % 2^29) (lt : m < 2^1024) (odd : m % 2 = 1)
    (inv : (m*n0.val + 1) % 2^64 = 0) : Modulus ⟨t,a,n0⟩ m := by
  refine ⟨eq,bound,pad,?_,lt,odd⟩
  change (n0.val * (digit a 0).toNat + 1) % 2^29 = 0
  rw [word, mul_comm, Nat.add_mod, Nat.mod_mul_mod, ← Nat.add_mod,
    ← Nat.mod_mod_of_dvd _ (by decide : 2^29 ∣ 2^64), inv]
  rfl

theorem square_rr (hf : Modulus f m) (a : Red) (ha : Valid a) (he : value a = 2^2048 % m) :
    f.mul_self a ⦃ r => Valid r ∧ value r < 2*m ∧ value r ≡ 2^3052 [MOD m] ⦄ := by
  have pos : 0 < m := by have := hf.odd; omega
  have lt : value a < 2*m := by rw [he]; have := Nat.mod_lt (2^2048) pos; omega
  have small := product_lt hf lt lt
  apply WP.spec_mono (product_spec hf a a a .self rfl rfl ha ha small)
  intro r h
  obtain ⟨le,eq⟩ := h.result small
  refine ⟨h.1,le,mont_cancel (coprime_two_pow_odd hf.odd 1044) (eq.trans ?_)⟩
  unfold Nat.ModEq
  rw [he, Nat.mod_mul_mod, Nat.mul_mod_mod]
  rfl

theorem adjust_rr (hf : Modulus f m) (a b : Red) (ha : Valid a) (lt : value a < 2*m)
    (he : value a ≡ 2^3052 [MOD m]) (hb : Valid b) (eb : value b = 2^80) :
    f.mul_by a b ⦃ r => Valid r ∧ value r < 2*m ∧ value r ≡ radix*radix [MOD m] ⦄ := by
  have small : value a * value b < m * radix := by rw [eb]; unfold radix; omega
  apply WP.spec_mono (product_spec hf a a b (.byWord b) rfl rfl ha hb small)
  intro r h
  obtain ⟨le,eq⟩ := h.result small
  refine ⟨h.1,le,mont_cancel (coprime_two_pow_odd hf.odd 1044) (eq.trans ?_)⟩
  rw [eb]
  exact he.mul_right (2^80)

theorem leave (hf : Modulus f m) (a b : Red) (e : Nat) (ha : Power m x e a)
    (hb : Valid b) (eb : value b = 1) :
    f.mul_by a b ⦃ r => Valid r ∧ value r ≤ m ∧ value r ≡ x^e [MOD m] ⦄ := by
  have small : value a * value b < m * radix := by
    rw [eb, mul_one]; unfold radix; have := ha.small; omega
  apply WP.spec_mono (product_spec hf a a b (.byWord b) rfl rfl ha.valid hb small)
  intro r h
  have eq := (h.result small).2
  rw [eb,mul_one] at eq
  refine ⟨h.1,?_,mont_cancel (coprime_two_pow_odd hf.odd 1044) (eq.trans ha.eq)⟩
  obtain ⟨q,hq,v⟩ := h.2
  rw [eb,mul_one] at v
  have bound := Nat.mul_le_mul_left m (show q+1 ≤ 2^1044 by omega)
  rw [Nat.mul_succ] at bound
  have := ha.small
  have := hf.size
  omega

theorem finish (z a n : Norm) (h : wordsNat a.val ≤ wordsNat n.val) :
    (do
      let lt ← low.x86_64.bignum_cmp_lt.bignum_cmp_lt a.to_slice n.to_slice
      let ge ← 1#u64 - lt
      let s ← rsa.low.x86_64.bignum_optsub.bignum_optsub z.to_slice a.to_slice n.to_slice ge
      ok (Array.from_slice z s))
      ⦃ r => wordsNat r.val = wordsNat a.val % wordsNat n.val ⦄ := by
  step as ⟨lt,hlt⟩
  simp only [Array.val_to_slice] at hlt
  step as ⟨ge,hge⟩
  · split at hlt <;> scalar_tac
  step as ⟨s,hs,hv⟩
  rw [Array.from_slice_val _ _ (by simpa using hs),hv,hge,hlt]
  simp only [Array.val_to_slice]
  rcases h.eq_or_lt with he | hl
  · simp [he]
  · simp [hl, Nat.mod_eq_of_lt hl]

theorem width (a : Norm) : wordsNat a.val < 2^1024 := by
  have h := wordsNat_lt' a.val
  rw [a.property] at h
  exact h

/-- The input montifier uses 1024 bits. Squaring it and multiplying by
2^80 under RSAZ's 1044-bit reduction yields the new radix squared. -/
theorem mod_exp_spec (t : Token) (z a e n rr : Norm) (n0 : U64)
    (odd : wordsNat n.val % 2 = 1) (inv : (wordsNat n.val*n0.val + 1) % 2^64 = 0)
    (rrEq : wordsNat rr.val = 2^2048 % wordsNat n.val) (lt : wordsNat a.val < wordsNat n.val) :
    mod_exp t z a e n rr n0 ⦃ r => wordsNat r.val =
      wordsNat a.val ^ wordsNat e.val % wordsNat n.val ⦄ := by
  let m := wordsNat n.val
  let x := wordsNat a.val
  let zero := Array.repeat 40#usize 0#u64
  let tbl := Array.repeat 576#usize 0#u64
  unfold mod_exp storage_crosses_page
  simp only [bind_ok,ite_self,lift,Array.to_slice_mut]
  step with norm_spec t zero n as ⟨nr,en,bn,pn,word⟩
  let f : Routines := ⟨t,nr,n0⟩
  have hf : Modulus f m := modulus_of_norm t n0 en bn pn word (width n) odd inv
  step with norm_spec t zero a as ⟨ar,ea,ba,pa,_⟩
  step with norm_spec t zero rr as ⟨r,er,br,pr,_⟩
  step with square_rr hf r (loose br pr) (er.trans rrEq) as ⟨s,vs,ls,es⟩
  step with two80_spec as ⟨c,vc,ec⟩
  step with adjust_rr hf s c vs ls es vc ec as ⟨rr',vr,lr,er'⟩
  step with one_spec as ⟨one,v1,e1⟩
  have l1 : value one < 2*m := by rw [e1]; have := hf.odd; omega
  have la : value ar < 2*m := by rw [ea]; unfold m; omega
  have start : f.mul zero rr' one ⦃ r => Power m x 0 r ⦄ := by
    have small := product_lt hf lr l1
    apply WP.spec_mono (product_spec hf zero rr' one (.separate rr' one) rfl rfl vr v1 small)
    intro r h
    obtain ⟨l,eq⟩ := h.result small
    refine ⟨h.1,l,mont_cancel (coprime_two_pow_odd hf.odd 1044) (eq.trans ?_)⟩
    rw [e1,mul_one,pow_zero,one_mul]
    exact er'
  step with start as ⟨o,ho⟩
  have enter : f.mul_by ar rr' ⦃ r => Power m x 1 r ⦄ := by
    have small := product_lt hf la lr
    apply WP.spec_mono (product_spec hf ar ar rr' (.byWord rr') rfl rfl (loose ba pa) vr small)
    intro r h
    obtain ⟨l,eq⟩ := h.result small
    refine ⟨h.1,l,mont_cancel (coprime_two_pow_odd hf.odd 1044) (eq.trans ?_)⟩
    rw [ea,pow_one,mul_assoc]
    exact er'.mul_left x
  step with enter as ⟨base,hb⟩
  step with scatter_power t tbl o 0#u32 (by decide) ho as ⟨t0,h0,_⟩
  step with scatter_power t t0 base 1#u32 (by decide) hb as ⟨t1,h1,k1⟩
  have sq : f.sqr o base 1#i32 ⦃ r => Power m x 2 r ⦄ :=
    sqr_power hf o (some base) 1#i32 (by decide) ho.valid.2 hb
  step with sq as ⟨b,hb2⟩
  step with scatter_power t t1 b 2#u32 (by decide) hb2 as ⟨t2,h2,k2⟩
  step with first_chain hf t t2 b hb2 (k2 0 (by decide) (k1 0 (by decide) h0))
    (k2 1 (by decide) h1) h2 as ⟨t3,z',h3⟩
  step with odds hf t t3 z' base hb h3 as ⟨tbl',z'',rows⟩
  step with read_window e 1019#usize 5#usize (by decide) (by decide) (by decide) as ⟨i,hi⟩
  have top : wordsNat e.val / 2^1019 < 32 := by have := width e; omega
  change i.val = wordsNat e.val / 2^1019 % 32 at hi
  rw [Nat.mod_eq_of_lt top] at hi
  have idx := as_index i (by omega)
  step with gather_power t z'' tbl' (i.cast .U32) (by omega) (rows _ (by omega)) as ⟨u,hu⟩
  rw [idx,hi] at hu
  step with windows hf t e tbl' u base rows hu as ⟨v,w,hv⟩
  have last : f.sqr_by v 4#i32 ⦃ r => Power m x (wordsNat e.val / 2^4 * 2^4) r ⦄ :=
    sqr_power hf v none 4#i32 (by decide) hv.valid.2 hv
  step with last as ⟨v',hv'⟩
  step with read_window e 0#usize 4#usize (by decide) (by decide) (by decide) as ⟨j,hj⟩
  have low : j.val = wordsNat e.val % 2^4 := by simpa using hj
  have jlt : j.val < 32 := by rw [low]; omega
  have jdx := as_index j jlt
  step with gather_power t w tbl' (j.cast .U32) (by omega) (rows _ (by omega)) as ⟨w',hw⟩
  step with mul_power hf hv' hw as ⟨p,hp⟩
  rw [jdx,low,mul_comm, Nat.div_add_mod] at hp
  step with leave hf p one _ hp v1 e1 as ⟨out,vo,lo,eo⟩
  step with red_spec t (Array.repeat 16#usize 0#u64) out vo (lo.trans_lt hf.size) as ⟨r,hr⟩
  apply WP.spec_mono (finish z r n (hr ▸ lo))
  intro res he
  rw [he,hr]
  exact eo

end rind.x86_64.rsaz
