module
public import Rind.X86_64.RsaLimbs
public import Rind.X86_64.CtEqual
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.rsa rind.Loop

/-!
# Inversion of the fixed public exponent

Each translated pass refines a recurrence on the remaining words. The
multiply-add and final exact division only need the low words of the
numerator, even when the high carry is nonzero.
-/

namespace rind.x86_64.rsaGen
open rind.x86_64.rsa PrivKey
open mid.rsa_priv.exponents (reduce_e invert_e invert_e_loop0 invert_e_loop1 invert_e_loop2
  divide_exact_e divide_exact_e_loop)

theorem e_eq : mid.rsa_priv.exponents.E = ok 65537#u64 := by
  unfold mid.rsa_priv.exponents.E mid.rsa_priv.exponents.PUBLIC_EXPONENT
  rfl

private theorem digit_spec (x : U64) (i : U32) (hi : i.val < 4) :
    reduce_e.digit x i ⦃ v => v.val = x.val / 65536 ^ i.val % 65536 ⦄ := by
  unfold reduce_e.digit
  step as ⟨j,hj⟩
  step as ⟨v,hv⟩
  rw [UScalar.val_and, hv, hj, Nat.shiftRight_eq_div_pow, pow_mul, show (65535#u64).val = 2 ^ 16 - 1 by rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  rfl

set_option maxHeartbeats 500000 in
theorem red_spec (v : U64) : reduce_e v ⦃ r => r.val = reduce v.val ⦄ := by
  unfold reduce_e
  simp only [lift, bind_ok, e_eq]
  step with digit_spec v 0#u32 (by decide) as ⟨a,ha⟩
  step with digit_spec v 2#u32 (by decide) as ⟨c,hc⟩
  step as ⟨e2,he2⟩
  step with digit_spec v 1#u32 (by decide) as ⟨b,hb⟩
  step with digit_spec v 3#u32 (by decide) as ⟨d,hd⟩
  simp at ha hb hc hd he2
  let x := v.val % 65536 + v.val / 65536^2 % 65536 + 2 * E - v.val / 65536 % 65536 - v.val / 65536^3 % 65536
  let t := core.num.U64.wrapping_sub (core.num.U64.wrapping_sub
    (core.num.U64.wrapping_add (core.num.U64.wrapping_add a c) e2) b) d
  have ht : t.val = x := by
    simp only [t, x, E, core.num.U64.wrapping_sub_val_eq, core.num.U64.wrapping_add_val_eq, UScalar.size, UScalarTy.numBits]
    norm_num; omega
  step with digit_spec t 0#u32 (by decide) as ⟨u,hu⟩
  step with digit_spec t 1#u32 (by decide) as ⟨w,hw⟩
  change u.val = t.val / 65536 ^ 0 % 65536 at hu
  change w.val = t.val / 65536 ^ 1 % 65536 at hw
  rw [ht, pow_zero, Nat.div_one] at hu
  rw [ht, pow_one] at hw
  let y := x % 65536 + E - x / 65536 % 65536
  let m := core.num.U64.wrapping_sub (core.num.U64.wrapping_add u 65537#u64) w
  have hm : m.val = y := by
    simp only [m, y, E, core.num.U64.wrapping_sub_val_eq, core.num.U64.wrapping_add_val_eq,
      UScalar.size, UScalarTy.numBits, show (65537#u64).val = 65537 by rfl]
    omega
  step with borrow_spec m 65537#u64 0#u64 (by decide) as ⟨r,br,hbr,hr⟩
  have hr' : r.val < W := by unfold W; scalar_tac
  change (m.val : Int) - 65537 - 0 = r.val - 2 ^ 64 * br.val at hr
  rw [hm] at hr
  have he : br.val = if y < E then 1 else 0 := by unfold W at hr'; unfold E; split <;> omega
  rw [mask_eq _ _ he]
  simp only [bind_ok, WP.spec_ok, core.num.U64.wrapping_add_val_eq, UScalar.size, UScalarTy.numBits]
  change _ = if y < E then y else y - E
  unfold flags
  split
  · rw [show (65537#u64 &&& ones).val = 65537 by rfl]; unfold E at *; unfold W at hr'; omega
  · rw [show (65537#u64 &&& 0#u64).val = 0 by rfl]; unfold E at *; unfold W at hr'; omega

private theorem sum_spec (m : Slice U64) (hl : m.length ≤ 128) :
    invert_e_loop0 ⟨0#usize,m.len⟩ m 0#u64 ⦃ s => s.val = wordSum m.length (value m) ⦄ := by
  have hw : value m < W ^ m.length := by rw [W, ← pow_mul]; exact ltWidth _
  have hsum := (wordSum_spec _ _ hw).1
  unfold invert_e_loop0
  apply range_loop' m.length (fun i (s : U64) => s.val + wordSum (m.length-i) (wordsNat (m.val.drop i)) =
      wordSum m.length (value m)) _ _ _ ⟨0#usize,m.len⟩ 0#u64 rfl (by simp) ?_
  · intro it s he hs h
    simp only [invert_e_loop0.body]
    rsa_next it m.length hnext hlt hstep heq
    · simpa [heq, wordSum] using h
    · step as ⟨w,hw⟩
      step with red_spec w as ⟨r,hr⟩
      simp only [lift, bind_ok, WP.spec_ok, hstep]
      have hd : wordsNat (m.val.drop it.start.val) = w.val + W * wordsNat (m.val.drop (it.start.val+1)) := by
        rw [List.drop_eq_getElem_cons (show it.start.val < m.val.length from hlt), wordsNat_cons, hw]
      have hwl : w.val < W := by unfold W; scalar_tac
      rw [show m.length - it.start.val = (m.length - (it.start.val + 1)) + 1 by omega, wordSum, hd,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hwl, Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt hwl, Nat.zero_add, ← hr] at h
      refine ⟨hnext, trivial, hlt, ?_⟩
      rw [core.num.U64.wrapping_add_val_eq, UScalar.size, UScalarTy.numBits, Nat.mod_eq_of_lt (by unfold E at hsum; omega)]
      omega
  · simp [value]

private theorem square (a b : U64) (ha : a.val < E) (hb : b.val < E) :
    (core.num.U64.wrapping_mul a b).val = a.val * b.val := by
  rw [core.num.U64.wrapping_mul_val_eq, Nat.mod_eq_of_lt]
  exact lt_trans (Nat.mul_lt_mul'' ha hb) (by rw [UScalar.size, UScalarTy.numBits]; decide)

private theorem red_lt (x : U64) : reduce x.val < E := by
  rw [reduce_spec _ (by unfold W; scalar_tac)]; exact Nat.mod_lt _ (by decide)

private theorem fermat_loop (x : U64) (hx : x.val < E) :
    invert_e_loop1 ⟨1#i32,16#i32⟩ x x ⦃ r => r.val = fermat x.val 15 ⦄ := by
  unfold invert_e_loop1
  apply loop.spec_decr_nat (fun st => 16 - st.1.start.val.toNat)
    (fun st : core.ops.range.Range I32 × U64 => st.1.end.val = 16 ∧
      1 ≤ st.1.start.val ∧ st.1.start.val ≤ 16 ∧ st.2.val < E ∧
      st.2.val = fermat x.val (st.1.start.val.toNat - 1))
  · rintro ⟨it,y⟩ ⟨he,hs,hl,hy,hf⟩
    simp only at he hs hl hy hf
    simp only [invert_e_loop1.body]
    simp only [core.iter.range.IteratorRange.next, core.iter.range.StepI32, core.iter.range.IScalarStep]
    have hm : it.start.val < I32.max := by scalar_tac
    simp [liftFun2, liftFun1, core.cmp.impls.PartialOrdI32.lt, core.clone.impls.CloneI32.clone,
      core.iter.range.IScalarStep.forward_checked, hm, he]
    split
    · simp only [bind_ok, lift]
      step with red_spec _ as ⟨u,hu⟩
      step with red_spec _ as ⟨v,hv⟩
      have hu' : u.val < E := hu ▸ red_lt _
      refine ⟨he, ?_, ?_, hv ▸ red_lt _, ?_, ?_⟩
      all_goals simp only [IScalar.ofInt_val_eq]
      all_goals try omega
      rw [hv, square u x hu' hx, hu, square y y hy hy, hf,
        show (it.start.val + 1).toNat - 1 = it.start.val.toNat - 1 + 1 by omega, fermat]
    · rw [show it.start.val = 16 by omega] at hf
      simp only [bind_ok]; apply (WP.spec_ok _).mpr; exact hf
  · exact ⟨rfl, by simp, by simp, hx, rfl⟩

private def newton (i : Nat) := i * ((2 + W - E * i % W) % W) % W

private theorem e_inv_spec : divide_exact_e.E_INV ⦃ inv => inv.val = eInv ⦄ := by
  unfold divide_exact_e.E_INV
  simp only [e_eq, lift, bind_ok]
  apply WP.spec_bind (Pₘ := fun i : U64 => i.val = eInv)
  · unfold divide_exact_e.E_INV_loop
    apply loop.spec_decr_nat (fun st => 5 - st.2.val.toNat)
      (fun st : U64 × I32 => 0 ≤ st.2.val ∧ st.2.val ≤ 5 ∧ st.1.val = newton^[st.2.val.toNat] E)
    · rintro ⟨v,i⟩ ⟨hi,hl,hv⟩
      simp only at hi hl hv
      simp only [divide_exact_e.E_INV_loop.body, lift, bind_ok]
      split
      · step as ⟨j,hj⟩
        refine ⟨by omega, by scalar_tac, ?_, by scalar_tac⟩
        rw [show j.val.toNat = i.val.toNat + 1 by omega, Function.iterate_succ_apply', ← hv]
        simp only [newton, E, W, core.num.U64.wrapping_mul_val_eq, core.num.U64.wrapping_sub_val_eq,
          UScalar.size, UScalarTy.numBits, show (65537#u64).val = 65537 by rfl, show (2#u64).val = 2 by rfl]
        rw [Nat.add_sub_assoc (Nat.mod_lt _ (by decide)).le]
      · rw [show i.val.toNat = 5 by scalar_tac] at hv
        exact (WP.spec_ok _).mpr (hv.trans (by decide +kernel : newton^[5] E = eInv))
    · exact ⟨by simp, by simp, rfl⟩
  · intro inv hi
    have h : core.num.U64.wrapping_mul inv 65537#u64 = 1#u64 := by
      apply UScalar.eq_of_val_eq
      rw [core.num.U64.wrapping_mul_val_eq, hi, mul_comm]
      simp only [UScalar.size, UScalarTy.numBits]; exact inv_word
    simp [h, massert, hi]

private theorem wide_spec (m t c : U64) :
    (core.num.U128.wrapping_add
      (core.num.U128.wrapping_mul (core.convert.num.FromU128U64.from m) (core.convert.num.FromU128U64.from t))
      (core.convert.num.FromU128U64.from c)).val = m.val * t.val + c.val := by
  have hm : m.val ≤ 2 ^ 64 - 1 := by scalar_tac
  have ht : t.val ≤ 2 ^ 64 - 1 := by scalar_tac
  have hc : c.val < 2 ^ 64 := by scalar_tac
  have hw := Nat.mul_le_mul hm ht
  simp only [core.num.U128.wrapping_add_val_eq, core.num.U128.wrapping_mul_val_eq,
    core.convert.num.FromU128U64.from_val_eq, UScalar.size, UScalarTy.numBits]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem multiply_spec (m z : Slice U64) (t : U64) (hz : z.length = m.length) :
    invert_e_loop2 ⟨0#usize,m.len⟩ m z t 1#u64 ⦃ o =>
      o.length = m.length ∧ value o = (value m * t.val + 1) % W ^ m.length ⦄ := by
  unfold invert_e_loop2
  apply range_loop' m.length (fun i (st : Slice U64 × U64) =>
      st.1.length = m.length ∧ wordsNat (st.1.val.take i) + 2 ^ (64*i) * st.2.val =
      wordsNat (m.val.take i) * t.val + 1) _ _ _ ⟨0#usize,m.len⟩ (z,1#u64) rfl (by simp) ?_
  · rintro it ⟨o,c⟩ he hs ⟨ho,hv⟩
    simp only at ho hv
    simp only [invert_e_loop2.body]
    rsa_next it m.length hnext hlt hstep heq
    · rw [heq, List.take_of_length_le ho.le, List.take_length] at hv
      have hb := ltWidth o
      rw [ho] at hb
      refine ⟨ho, ?_⟩
      rw [value, value, ← hv, W, ← pow_mul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
    · step as ⟨u,hu⟩
      simp only [lift, bind_ok]
      step as ⟨o',ho'⟩
      step as ⟨h,hh⟩
      rw [hstep]
      refine ⟨hnext,rfl,hlt,by simp [ho',ho],?_⟩
      rw [ho', take_step _ _ _ (by omega), UScalar.cast_val_eq, wide_spec, UScalar.cast_val_eq, hh,
        wide_spec, Nat.shiftRight_eq_div_pow, wordsNat_take_succ _ _ hlt, getElem!_pos m.val _ hlt, ← hu, Nat.mul_succ, pow_add]
      have hc : u.val * t.val + c.val < 2 ^ 128 := by
        have := Nat.mul_le_mul (show u.val ≤ 2 ^ 64 - 1 by scalar_tac) (show t.val ≤ 2 ^ 64 - 1 by scalar_tac)
        scalar_tac
      simp only [UScalarTy.numBits]
      rw [Nat.mod_eq_of_lt (show (u.val * t.val + c.val) / 2 ^ 64 < 2 ^ 64 by omega),
        Nat.mul_assoc (2 ^ (64 * it.start.val)), Nat.add_assoc, ← Nat.mul_add, Nat.mod_add_div]
      linear_combination hv
  · exact ⟨hz, by simp [wordsNat_nil]⟩

private theorem quotient_step (w b d c inv : U64)
    (hborrow : c.val ≤ 1) (hd : (w.val : Int) - b.val - 0 = d.val - 2 ^ 64 * c.val)
    (hi : inv.val = eInv) :
    (core.num.U64.wrapping_mul d inv).val = (w.val + W - b.val) % W * eInv % W ∧
    c.val = if w.val < b.val then 1 else 0 := by
  have hw : w.val < 2 ^ 64 := by scalar_tac
  have hb : b.val < 2 ^ 64 := by scalar_tac
  have hd' : d.val < 2 ^ 64 := by scalar_tac
  have he : d.val = (w.val + W - b.val) % W := by unfold W; omega
  rw [core.num.U64.wrapping_mul_val_eq, he, hi, UScalar.size, UScalarTy.numBits]
  exact ⟨rfl, by split <;> omega⟩

private theorem high_word (q c : U64) (hc : c.val ≤ 1) (t : U128)
    (ht : t.val = (core.num.U128.wrapping_mul (core.convert.num.FromU128U64.from q)
      (core.convert.num.FromU128U64.from 65537#u64)).val >>> 64) :
    (core.num.U64.wrapping_add (UScalar.cast .U64 t) c).val = q.val * E / W + c.val := by
  have hq : q.val < 2 ^ 64 := by scalar_tac
  simp only [core.num.U64.wrapping_add_val_eq, UScalar.cast_val_eq, ht,
    core.num.U128.wrapping_mul_val_eq, core.convert.num.FromU128U64.from_val_eq, UScalar.size, UScalarTy.numBits,
    Nat.shiftRight_eq_div_pow, show (65537#u64).val = 65537 by rfl, E, W]
  rw [Nat.mod_eq_of_lt (show q.val * 65537 < 2 ^ 128 by omega)]
  rw [Nat.mod_eq_of_lt (show q.val * 65537 / 2 ^ 64 < 2 ^ 64 by omega)]
  omega

private theorem divide_spec (x : Slice U64) :
    divide_exact_e x ⦃ z => z.length = x.length ∧ value z = exactE x.length (value x) 0 ⦄ := by
  unfold divide_exact_e divide_exact_e_loop
  apply range_loop' x.length (fun i (st : Slice U64 × U64) => st.1.length = x.length ∧
      wordsNat (st.1.val.take i) + 2 ^ (64 * i) * exactE (x.length - i) (wordsNat (st.1.val.drop i)) st.2.val =
      exactE x.length (value x) 0) _ _ _ ⟨0#usize,x.len⟩ (x,0#u64) rfl (by simp) ?_
  · rintro it ⟨z,b⟩ he hs ⟨hz,h⟩
    simp only at hz h
    simp only [divide_exact_e_loop.body]
    rsa_next it x.length hnext hlt hstep heq
    · rw [heq, List.take_of_length_le hz.le, Nat.sub_self, exactE, mul_zero, Nat.add_zero] at h
      exact ⟨hz,h⟩
    · have hlt' : it.start.val < z.val.length := by rw [← Slice.length,hz]; exact hlt
      step as ⟨w,hw⟩
      step with borrow_spec w b 0#u64 (by decide) as ⟨d,c,hc,hd⟩
      step with e_inv_spec as ⟨inv,hi⟩
      simp only [lift, bind_ok, e_eq]
      let q := core.num.U64.wrapping_mul d inv
      step as ⟨o,ho⟩
      step as ⟨u,hu⟩
      step as ⟨t,ht⟩
      have hu' : u = q := by rw [hu, ← getElem!_pos, ho, Slice.set_val_eq, getElem!_set_self _ _ _ hlt']
      rw [hu'] at ht
      obtain ⟨hq,hc'⟩ := quotient_step w b d c inv hc hd hi
      have hq' := high_word q c hc t ht
      rw [hstep]
      refine ⟨hnext,rfl,hlt,by simp [ho,hz],?_⟩
      rw [ho, take_step _ _ _ hlt', Slice.set_val_eq, List.drop_set_of_lt (by omega), hq', hc']
      have hwl : w.val < W := by unfold W; scalar_tac
      rw [show x.length - it.start.val = (x.length - (it.start.val + 1)) + 1 by omega, exactE,
        List.drop_eq_getElem_cons hlt', wordsNat_cons, ← hw,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hwl, Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt hwl, Nat.zero_add, ← hq] at h
      rw [Nat.mul_succ, pow_add, Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add]
      exact h
  · exact ⟨rfl, by simp [value,wordsNat_nil]⟩

theorem invert_e_spec (m z : Slice U64) (hl : m.length ≤ 128) (hz : z.length = m.length) :
    invert_e m z ⦃ b o => o.length = m.length ∧
      (b = true → invert m.length (value m) = some (value o)) ⦄ := by
  unfold invert_e
  step with sum_spec m hl as ⟨s,hs⟩
  step with red_spec s as ⟨x,hx⟩
  step with is_zero_spec x as ⟨u,hu⟩
  simp only [low.ct.into_public, bind_ok, e_eq, lift]
  split
  · exact (WP.spec_ok _).mpr ⟨hz, by simp⟩
  · rename_i hn
    have hne : x.val ≠ 0 := by
      intro h
      rw [ite_eq_left h] at hu
      exact hn (UScalar.eq_of_val_eq hu)
    have hlt : x.val < E := hx ▸ red_lt s
    step with fermat_loop x hlt as ⟨i,hi⟩
    have hit : i.val < E := by rw [hi, fermat_spec _ _ hlt]; exact Nat.mod_lt _ (by decide)
    let t := core.num.U64.wrapping_sub 65537#u64 i
    have ht : t.val = E - i.val := by
      simp only [t, E, core.num.U64.wrapping_sub_val_eq, UScalar.size, UScalarTy.numBits,
        show (65537#u64).val = 65537 by rfl]
      unfold E at hit; omega
    step with multiply_spec m z t hz as ⟨p,hp,hv⟩
    step with divide_spec p as ⟨o,ho,ho'⟩
    refine ⟨ho.trans hp, fun _ => ?_⟩
    rw [invert, ← hs, ← hx, ite_eq_right hne, ho', hp, hv]
    rw [show (core.num.U64.wrapping_sub 65537#u64 i).val = E - i.val from ht, hi]

end rind.x86_64.rsaGen
