module
public import Rind.Armv7.Nist.P521.Rows
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow rind.spec

/-! Interleaved multiplication and reduction modulo the P-521 order.
The 55 spare bits keep the two extra accumulator limbs zero at each
iteration boundary, even before the low digit is canceled. -/

namespace rind.armv7.nist.P521
open low.generic.limb32
set_option exponentiation.threshold 768

private theorem returns {α : Type} {m : Result α} {x : α} (h : m ⦃ r => r = x ⦄) : m = ok x := by
  cases m with
  | ret y => rw [(WP.spec_ok y).mp h]
  | vis e k => exact absurd h (by simp [WP.spec_vis])
  | div => exact absurd h (by simp [WP.spec_div])

private theorem n_inv : p521.N_INV_NEG ⦃ i => i.val = 2041157063 ⦄ := by
  let body := fun p : U32 × I32 => p521.N_INV_NEG_loop.body 2436391945#u32 p.1 p.2
  have next (x y : U32) (i j : I32) (hi : i.val < 4) (hj : j.val = i.val + 1)
      (hy : x.val * (2 + (2 ^ 32 - 2436391945 * x.val % 2 ^ 32)) % 2 ^ 32 = y.val) :
      body (x, i) = ok (cont (y, j)) := by
    apply returns
    simp only [body, p521.N_INV_NEG_loop.body, ite_eq_left (show i < 4#i32 from hi), lift, bind_ok]
    step as ⟨k, hk⟩
    have he : k = j := IScalar.eq_of_val_eq (by omega)
    rw [he]
    congr 3
    apply UScalar.eq_of_val_eq
    simp only [core.num.U32.wrapping_mul_val_eq, core.num.U32.wrapping_sub_val_eq, UScalar.size,
      UScalarTy.numBits, Nat.mul_mod_mod]
    exact hy
  have run {x y} (h : body x = ok (cont y)) : loop body x = loop body y := by rw [loop, h, bind_ok]
  have hh : p521.N_INV_NEG_loop 2436391945#u32 3014208537#u32 0#i32 = ok 2253810233#u32 := by
    unfold p521.N_INV_NEG_loop
    change loop body (3014208537#u32, 0#i32) = _
    rw [run (next 3014208537#u32 1305921081#u32 0#i32 1#i32 (by decide) rfl rfl)]
    rw [run (next 1305921081#u32 482765369#u32 1#i32 2#i32 (by decide) rfl rfl)]
    rw [run (next 482765369#u32 2253810233#u32 2#i32 3#i32 (by decide) rfl rfl)]
    rw [run (next 2253810233#u32 2253810233#u32 3#i32 4#i32 (by decide) rfl rfl)]
    rw [loop, show body (2253810233#u32, 4#i32) = ok (done 2253810233#u32) by
      simp [body, p521.N_INV_NEG_loop.body], bind_ok]
  unfold p521.N_INV_NEG
  step as ⟨w, hw⟩
  have hn : UScalar.cast .U32 w = 2436391945#u32 := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq, UScalarTy.numBits, hw]
    unfold p521.N
    rfl
  have hi : core.num.U32.wrapping_mul 2436391945#u32 3#u32 ^^^ 2#u32 = 3014208537#u32 := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.val_xor, core.num.U32.wrapping_mul_val_eq, UScalar.size, UScalarTy.numBits]
    rfl
  simp only [lift, bind_ok, hn, hi, hh, core.num.U32.wrapping_neg, WP.spec_ok]
  rfl

private theorem skip_set (x : Acc) (i : Usize) (v : U32) (hi : 18 ≤ i.val) :
    limbPrefix (x.set i v).val 18 = limbPrefix x.val 18 := by
  rw [Std.Array.set_val_eq, limbPrefix, List.take_set, List.set_eq_of_length_le (by simp; omega)]
  rfl

/-- The two extra slots read by Rust hold zero. The carry from the last
column fits entirely in slot 17, leaving slot 18 zero for the next row. -/
private theorem carry_out (t a : Acc) (n : Limbs521) (m : U32) (k : U64)
    (hn : eval521 n = n521) (ht : t.val[18]! = 0#u32) (ht' : t.val[19]! = 0#u32)
    (hp : Cancels t n m a 18 k.val) :
    (do
      let u ← t.index_usize 18#usize
      let s := core.num.U64.wrapping_add (core.convert.num.FromU64U32.from u) k
      let j ← 18#usize - 1#usize
      let b ← a.update j (UScalar.cast .U32 s)
      let i ← 18#usize + 1#usize
      let v ← t.index_usize i
      let h ← s >>> core.num.U32.BITS
      b.update 18#usize (core.num.U32.wrapping_add v (UScalar.cast .U32 h))) ⦃ r =>
      r.val[18]! = 0#u32 ∧ ∃ d < B,
        B * limbPrefix r.val 18 = limbPrefix t.val 18 + d * n521 ⦄ := by
  step as ⟨u, hu⟩
  have hu' : u = 0#u32 := hu.trans ((getElem!_pos t.val 18 (by simp)).symm.trans ht)
  have hsum : core.num.U64.wrapping_add (core.convert.num.FromU64U32.from u) k = k := by
    apply UScalar.eq_of_val_eq
    rw [hu', core.num.U64.wrapping_add_val_eq, core.convert.num.FromU64U32.from_val_eq,
      show (0#u32).val = 0 by rfl, Nat.zero_add, UScalar.size, UScalarTy.numBits]
    exact Nat.mod_eq_of_lt k.hBounds
  rw [hsum]
  step as ⟨j, hj⟩
  rw [show j = 17#usize from UScalar.eq_of_val_eq hj]
  step as ⟨b, hb⟩
  step as ⟨j, hj⟩
  rw [show j = 19#usize from UScalar.eq_of_val_eq hj]
  step as ⟨v, hv⟩
  have hv' : v = 0#u32 := hv.trans ((getElem!_pos t.val 19 (by simp)).symm.trans ht')
  step with halves k as ⟨l, _, hl⟩
  have hl' : l = 0#u64 := by
    have := hp.1
    apply UScalar.eq_of_val_eq
    change l.val = 0
    unfold B at this
    omega
  rw [hv', hl']
  step as ⟨r, hr⟩
  rw [hr, skip_set _ _ _ (by decide)]
  refine ⟨?_, m.val, m.hBounds, by rw [hb]; exact hp.finish hn⟩
  rw [Std.Array.set_val_eq, show (18#usize).val = 18 by rfl, getElem!_pos _ 18 (by simp), List.getElem_set_self]
  rfl

private theorem multiplier (x i : U32) (hi : i.val = 2041157063) :
    lift (core.num.U32.wrapping_mul x i) ⦃ m => m.val = x.val * 2041157063 % B ⦄ := by
  simp only [lift, WP.spec_ok, core.num.U32.wrapping_mul_val_eq, UScalar.size, UScalarTy.numBits, hi, B]

private theorem cancel_low_spec (t : Acc) (n : Limbs521) (hn : eval521 n = n521)
    (ht : t.val[18]! = 0#u32) (ht' : t.val[19]! = 0#u32) :
    p521.cancel_low t n ⦃ r =>
      r.val[18]! = 0#u32 ∧ ∃ m < B,
        B * limbPrefix r.val 18 = limbPrefix t.val 18 + m * n521 ⦄ := by
  unfold p521.cancel_low
  apply WP.spec_bind (Std.Array.index_usize_spec t 0#usize (by simp))
  intro x hx
  apply WP.spec_bind n_inv
  intro i hi
  apply WP.spec_bind (multiplier x i hi)
  intro m hm
  rw [← getElem!_pos, show (0#usize).val = 0 by rfl] at hx
  rw [hx] at hm
  apply WP.spec_bind (Std.Array.index_usize_spec n 0#usize (by simp))
  intro y hy
  apply WP.spec_bind (mul_add_spec x m y 0#u64 (by decide))
  intro s hs
  apply WP.spec_bind (halves s)
  rintro c ⟨hc, he⟩
  rw [← getElem!_pos, show (0#usize).val = 0 by rfl] at hy
  have hs' : s.val = t.val[0]!.val + m.val * n.val[0]!.val := by rw [← hx, ← hy]; exact hs
  rw [limbs_eq, bind_ok]
  apply WP.spec_bind (cancel_row t n m c (Cancels.first t n hn m hm s c hs' hc he))
  rintro ⟨a, k⟩ hp
  simp only [lift, bind_ok]
  exact carry_out t a n m k hn ht ht' hp

private theorem rows (x y n : Limbs521) (hx : eval521 x < n521) (hn : eval521 n = n521)
    (it : core.slice.iter.Iter U32) (ht : it.slice.val = y.val) (hi : it.i = 0) :
    p521.mont_mul_loop0 it x n (Array.repeat 20#usize 0#u32) ⦃ t =>
      Interleaved (eval521 x) (eval521 y) (limbPrefix t.val 18) 18 ⦄ := by
  unfold p521.mont_mul_loop0
  apply loop.spec_decr_nat (fun q => 18 - q.1.i)
    (fun q => q.1.slice.val = y.val ∧ q.1.i ≤ 18 ∧ q.2.val[18]! = 0#u32 ∧
      Interleaved (eval521 x) (limbPrefix y.val q.1.i) (limbPrefix q.2.val 18) q.1.i)
  · rintro ⟨i, a⟩ ⟨hs, hu, hz, hp⟩
    simp only at hs hu hz hp ⊢
    simp only [p521.mont_mul_loop0.body, core.slice.iter.IteratorSliceIter.next]
    have hl : i.slice.len.val = 18 := by simp [Slice.len, hs]
    split
    · rename_i hlt
      have hd : i.slice[i.i] = y.val[i.i]'(by simp; omega) := by
        change i.slice.val[i.i] = _
        simp only [hs]
      simp only [limbs_eq, bind_ok]
      step with product_row a x _ hp.1 hx as ⟨b, c, hb, hc, hb'⟩
      step as ⟨u, hv⟩
      have hv' : u = 0#u32 := hv.trans ((getElem!_pos b.val 18 (by simp)).symm.trans (hb'.trans hz))
      have hc' : c = 0#u64 := UScalar.eq_of_val_eq hc
      simp only [lift, bind_ok, hv', hc']
      step as ⟨v, hv⟩
      rw [show core.num.U64.wrapping_add (core.convert.num.FromU64U32.from 0#u32) 0#u64 >>>
        core.num.U32.BITS = ok 0#u64 from rfl, bind_ok]
      step as ⟨j, hj⟩
      rw [show j = 19#usize from UScalar.eq_of_val_eq hj]
      step as ⟨w, hw⟩
      have h18 : w.val[18]! = 0#u32 := by
        rw [hw, hv, Std.Array.set_val_eq, Std.Array.set_val_eq,
          show (18#usize).val = 18 by rfl, show (19#usize).val = 19 by rfl, getElem!_pos _ 18 (by simp),
          List.getElem_set_ne (by decide), List.getElem_set_self]
        rfl
      have h19 : w.val[19]! = 0#u32 := by
        rw [hw, Std.Array.set_val_eq, show (19#usize).val = 19 by rfl, getElem!_pos _ 19 (by simp), List.getElem_set_self]
        rfl
      step with cancel_low_spec w n hn h18 h19 as ⟨r, hr, m, hm, he⟩
      rw [hw, hv, skip_set _ _ _ (by decide), skip_set _ _ _ (by decide), hb, hd] at he
      refine ⟨hs, by omega, hr, ?_, by omega⟩
      rw [limbPrefix_succ _ _ (by simp; omega)]
      exact hp.step hx _ m _ (UScalar.hBounds _) hm he
    · rw [show i.i = 18 by omega, entire y] at hp
      simpa [WP.spec_ok] using hp
  · dsimp only
    rw [hi]
    exact ⟨ht, by decide, rfl, Interleaved.zero _⟩

theorem mont_mul_spec (x y : Limbs521) (hx : eval521 x < n521) (_hy : eval521 y < n521) :
    p521.mont_mul x y ⦃ r => eval521 r = nInv * eval521 x * eval521 y % n521 ⦄ := by
  unfold p521.mont_mul
  step with split_spec p521.N as ⟨n, hn⟩
  rw [wordsNat_N] at hn
  simp only [SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  step with rows x y n hx hn ⟨.from y.val (by scalar_tac), 0⟩ (by simp) rfl as ⟨t, ht⟩
  rw [limbs_eq, bind_ok]
  step as ⟨s, hs, hl⟩
  simp only [core.array.TryFromArrayCopySlice.try_from, hl, show (18#usize).val = 18 from rfl,
    ↓reduceDIte, bind_ok, core.result.Result.expect]
  have he : limbsNat s.val = limbPrefix t.val 18 := by
    simp [hs, List.slice, limbPrefix, limbsNat]
  apply WP.spec_mono (subtract_spec _ ?_)
  · intro r hr
    rw [hr, eval521, Array.from_val, he, ht.finish, Nat.mul_assoc]
  · rw [eval521, Array.from_val, he]
    exact ht.1

end rind.armv7.nist.P521
