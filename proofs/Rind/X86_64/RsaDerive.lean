module
public import Rind.X86_64.RsaGcd
public import Rind.X86_64.RsaInvert
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.rsa rind.Loop

/-!
# The canonical exponent returned by the Rust derivation

The GCD, product and inversion compute the least nonnegative inverse.
The two CRT inversions and minimum-size test may discard a key. Whenever
a key survives, its actual d is below the least common multiple.
-/

namespace rind.x86_64.rsaGen
open rind.x86_64.rsa PrivKey mid.rsa_priv.exponents

theorem back_take {N : Usize} (a : Std.Array U64 N) (back : Slice U64 → Std.Array U64 N)
    (hb : ∀ s, (back s).val = a.val.setSlice! 0 s.val) (s : Slice U64) (k : Nat)
    (hk : s.length = k) (hle : k ≤ N.val) : (back s).val.take k = s.val := by
  rw [hb, List.setSlice!]
  simp only [List.take_zero, List.nil_append, Nat.sub_zero, Array.property,
    Nat.min_eq_left (show s.val.length ≤ N.val by exact hk.le.trans hle), List.take_length]
  exact List.take_left' hk

private theorem minus_one (p : Slice U64) (h : value p % 2 = 1) (hp : 0 < p.val.length) :
    value (p.set 0#usize (p.val[0] ^^^ 1#u64)) = value p - 1 := by
  have hh := wordsNat_mod_two p.val hp
  have hodd : p.val[0].val % 2 = 1 := hh.symm.trans h
  have hu : (p.val[0] ^^^ 1#u64).val + 1 = p.val[0].val := by
    rw [UScalar.val_xor, show (1#u64).val = 1 by rfl, Nat.xor_one_of_odd (Nat.odd_iff.mpr hodd)]
    omega
  have he := wordsNat_set p.val 0 (p.val[0] ^^^ 1#u64) hp
  simp only [mul_zero, pow_zero, mul_one] at he
  rw [value, Slice.set_val_eq, show (0#usize).val = 0 by rfl, value]
  omega

private theorem high_loop (len n : Usize) (a : Std.Array U64 128#usize) (hn : n.val ≤ 128) :
    Exponents.derive_loop ⟨0#usize,n⟩ len a 1#u64 0#u64 ⦃ _ => True ⦄ := by
  unfold Exponents.derive_loop
  apply range_loop' n.val (fun _ (st : U64 × U64) => st.1.val ≤ 1)
    _ _ _ ⟨0#usize,n⟩ (1#u64,0#u64) rfl (by simp) (by simp)
  rintro it ⟨b,y⟩ he hs h
  simp only at h
  simp only [Exponents.derive_loop.body]
  rsa_next it n.val hnext hlt hstep heq
  · step as ⟨u,_⟩
    step with borrow_spec u 0#u64 b h as ⟨d,c,hc,_⟩
    split <;> simp only [lift, bind_ok, WP.spec_ok] <;> exact ⟨hnext,hstep,hlt,hc⟩

set_option maxHeartbeats 800000 in
theorem exponents_derive_spec (p q : Slice U64) (hl : 0 < p.length) (hu : p.length ≤ 64)
    (he : q.length = p.length) (hp : 2 < value p) (hq : 2 < value q)
    (hop : value p % 2 = 1) (hoq : value q % 2 = 1) :
    Exponents.derive p q ⦃ r => match r with
      | none => True
      | some k => wordsNat (k.d.val.take (2*p.length)) < Nat.lcm (value p-1) (value q-1) ⦄ := by
  have hpw := ltWidth p
  have hqw := ltWidth q
  rw [he] at hqw
  unfold Exponents.derive
  simp only [lift, bind_ok]
  step as ⟨p0,_,_,hp0,_⟩
  step as ⟨p',hp'⟩
  subst p'
  step as ⟨u,hw⟩
  step as ⟨a,ha⟩
  have hal : a.length = p.length := by simp [ha]
  have hav : value a = value p - 1 := by rw [ha,hw]; exact minus_one p hop hl
  step as ⟨q0,_,_,hq0,_⟩
  step as ⟨q',hq'⟩
  subst q'
  step as ⟨v,hw'⟩
  step as ⟨b,hb⟩
  have hbl : b.length = p.length := by simp [hb,he]
  have hbv : value b = value q - 1 := by rw [hb,hw']; exact minus_one q hoq (by rw [← Slice.length]; omega)
  step as ⟨c,_,_,hcl,_⟩
  step with gcd_spec b a c (by omega) (by omega) (by omega) (by scalar_tac) (by omega)
    as ⟨co,hco,hcv⟩
  step as ⟨n,hn⟩
  have hn' : n.val = 2 * p.length := by scalar_tac
  step as ⟨l,_,_,hll,_⟩
  unfold mid.rsa_priv.exponents.mul
  step with bignum_mul_spec l a co (by omega) as ⟨m,hml,hmv⟩
  have hfit : value a * value co < 2 ^ (64 * l.length) := by
    rw [show 64 * l.length = 64 * a.length + 64 * co.length by omega, pow_add]
    exact Nat.mul_lt_mul'' (ltWidth a) (ltWidth co)
  rw [Nat.mod_eq_of_lt hfit] at hmv
  change value m = value a * value co at hmv
  rw [hcv, hbl, hbv, hav] at hmv
  step as ⟨z,back,_,hz,hback⟩
  step with invert_e_spec m z (by omega) (by omega) as ⟨okd,d,hdl,hd⟩
  step as ⟨zp,_,_,hzp,_⟩
  step with invert_e_spec a zp (by omega) (by scalar_tac) as ⟨okp,dp,_,_⟩
  step as ⟨zq,_,_,hzq,_⟩
  step with invert_e_spec b zq (by omega) (by scalar_tac) as ⟨okq,dq,_,_⟩
  step with high_loop p.len n (back d) (by omega) as ⟨high⟩
  split
  · rename_i h
    have htrue := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
    specialize hd htrue
    rw [hml, hll, hn', hmv] at hd
    have hbound := derive_spec _ _ _ _ hu hp hq hpw hqw hd
    step with is_zero_spec high
    simp only [low.ct.into_public, bind_ok]
    split
    · simp only [WP.spec_ok]
      rw [back_take _ back hback d _ (by omega) (by scalar_tac)]
      exact hbound
    · simp [WP.spec_ok]
  · simp [WP.spec_ok]

end rind.x86_64.rsaGen
