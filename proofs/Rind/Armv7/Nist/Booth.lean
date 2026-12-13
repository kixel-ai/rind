module
public import Rind.Armv7.X25519Bytes
public import Rind.P384Comb
public import Rind.Armv7.Nist.Coordinates
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-! Five-bit Booth windows from the padded little-endian scalar. The P-384
comb uses the same signed digits. -/

namespace rind.armv7.nist
open low.generic.limb32 rind.spec.comb384
abbrev Padded := Std.Array U8 33#usize

private theorem pair (bytes : Padded) (i : Nat) (hi : i < 32) :
    leNat bytes.val / 256 ^ i % 65536 = bytes.val[i]!.val + 256 * bytes.val[i + 1]!.val := by
  have h (x : U8) : x.val < 256 := x.hBounds
  have hb := h bytes.val[i]!
  have hc := h bytes.val[i + 1]!
  unfold leNat
  rw [Nat.ofDigits_div_pow_eq_ofDigits_drop i (by decide) _ (fun _ hx => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hx
    exact h x), ← List.map_drop, List.drop_eq_getElem_cons (show i < bytes.val.length by simp; omega),
    List.drop_eq_getElem_cons (show i + 1 < bytes.val.length by simp; omega)]
  simp only [List.map_cons, Nat.ofDigits_cons, ← getElem!_pos]
  omega

private theorem read_pair (bytes : Padded) (b : Nat) (hb : b ≤ 254) :
    (bytes.val[b / 8]!.val + 256 * bytes.val[b / 8 + 1]!.val) / 2 ^ (b % 8) % 64 =
      leNat bytes.val / 2 ^ b % 64 := by
  rw [← pair bytes _ (by omega), show (256 : Nat) ^ (b / 8) = 2 ^ (8 * (b / 8)) by rw [Nat.pow_mul]]
  have h : 2 ^ (b % 8) * 64 ∣ 65536 := by
    rw [show 64 = 2 ^ 6 by decide, ← pow_add]
    exact Nat.pow_dvd_pow 2 (by omega : b % 8 + 6 ≤ 16)
  rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ h, Nat.mod_mul_right_div_self,
    Nat.div_div_eq_div_mul, ← pow_add, Nat.div_add_mod]

private theorem widen8 (x : U8) : (core.convert.num.FromU16U8.from x).val = x.val := by
  show (BitVec.setWidth 16 x.bv).toNat = x.bv.toNat
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (x.bv.isLt.trans (by decide))]

private def magnitude (v : BitVec 8) : BitVec 8 :=
  let sign := ~~~((v >>> 5) - 1)
  let d := ((63 - v) &&& sign) ||| (v &&& ~~~sign)
  (d >>> 1) + (d &&& 1)

private theorem recode : ∀ v : BitVec 8, v.toNat < 64 →
    (magnitude v).toNat = boothD v.toNat ∧ (~~~((v >>> 5) - 1) &&& 1).toNat = boothS v.toNat := by
  decide +kernel

theorem booth_w5_spec (bytes : Padded) (w : Usize) (hw : w.val ≤ 51) :
    p256.booth_w5 bytes w ⦃ d s =>
      d.val = boothD (window (leNat bytes.val) w.val) ∧ s.val = boothS (window (leNat bytes.val) w.val) ⦄ := by
  unfold p256.booth_w5
  apply WP.spec_bind (Pₘ := fun v : U8 => v.val = window (leNat bytes.val) w.val)
  · split
    · rename_i he
      step as ⟨a, ha⟩
      step as ⟨b, hb, _⟩
      rw [UScalar.val_and, show (63#u8).val = 2 ^ 6 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod,
        hb, Nat.shiftLeft_eq, window, ite_eq_left he, ha, ← getElem!_pos]
      have h := pair bytes 0 (by decide)
      rw [pow_zero, Nat.div_one] at h
      rw [U8.size, U8.numBits, UScalarTy.numBits]
      omega
    · rename_i he
      step as ⟨i, hi⟩
      step as ⟨bit, hbit⟩
      step as ⟨j, hj⟩
      step as ⟨a, ha⟩
      simp only [lift, bind_ok]
      step as ⟨j', hj'⟩
      step as ⟨b, hb⟩
      step as ⟨y, hy, _⟩
      step as ⟨s, hs⟩
      step as ⟨z, hz, _⟩
      have ha' : a.val < 2 ^ 8 := a.hBounds
      have hb' : b.val < 2 ^ 8 := b.hBounds
      rw [UScalar.val_and, show (63#u8).val = 2 ^ 6 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod,
        UScalar.cast_val_eq, hz, UScalar.val_or, hy, widen8, widen8, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
      simp only [U16.size, U16.numBits, UScalarTy.numBits]
      rw [Nat.mod_eq_of_lt (show b.val * 2 ^ 8 < 2 ^ 16 by omega),
        Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt ha', Nat.shiftLeft_eq,
        Nat.add_comm, Nat.mul_comm b.val, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 6 ∣ 2 ^ 8),
        ha, hb, ← getElem!_pos, ← getElem!_pos, hj', hj, hs, show 2 ^ 8 = 256 by decide, show 2 ^ 6 = 64 by decide,
        read_pair bytes bit.val (by omega),
        window, ite_eq_right he, hbit, hi]
  · intro v hv
    have h : v.val < 64 := by rw [hv]; unfold window; split <;> omega
    step as ⟨a, _, ha⟩
    simp only [lift, bind_ok, opaque_u8]
    step as ⟨b, _, hb⟩
    rw [← hv]
    have hr := recode v.bv h
    simp only [UScalar.val, UScalar.bv_and, UScalar.bv_or, UScalar.bv_not,
      core.num.U8.wrapping_sub_bv_eq, core.num.U8.wrapping_add_bv_eq, hb, ha]
    exact hr

/-- The input is padded with a zero so even the last two-byte load fits. -/
theorem padded_spec (it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U64))
    (v : Words) (hV : it.iter.slice.val = v.val) (hi : it.iter.i = it.count.val) (hk : it.count.val = 0) :
    p256.p256_montjscalarmul_loop1 it (Array.repeat 33#usize 0#u8)
      ⦃ bytes => leNat bytes.val = wordsNat v.val ⦄ := by
  have hVl : v.val.length = 4 := v.property
  unfold p256.p256_montjscalarmul_loop1
  apply loop.spec_decr_nat (fun x => 4 - x.1.count.val)
    (fun x => x.1.iter.slice.val = v.val ∧ x.1.iter.i = x.1.count.val ∧ x.1.count.val ≤ 4 ∧
      x.2.val.take (8 * x.1.count.val) = (v.val.take x.1.count.val).flatMap leBytes ∧ x.2.val[32]! = 0#u8)
  · rintro ⟨it, r⟩ ⟨hV, hi, hk, hr, hz⟩
    simp only at hV hi hk hr hz ⊢
    unfold p256.p256_montjscalarmul_loop1.body
    simp only [core.iter.adapters.enumerate.IteratorEnumerate.next, core.slice.iter.IteratorSliceIter.next]
    have hsl : it.iter.slice.len.val = 4 := by simp [Slice.len, hV]
    split
    · rename_i hlt
      have hk4 : it.count.val < 4 := by omega
      step*
      · have hw : it.iter.slice[it.iter.i] = v.val[it.count.val] := by
          show it.iter.slice.val[it.iter.i]'(by simp [Slice.len] at hlt; omega) = _
          simp only [hi, hV]
        refine ⟨hV, by omega, by omega, ?_, ?_, by omega⟩
        · rw [s_post2, s2_post, s1_post, Array.val_to_slice]
          have h := take_setSlice! r.val a.val i1.val (by simp; omega)
          simp only [show a.val.length = 8 by simp] at h
          rw [show 8 * x.val = i1.val + 8 by rw [x_post, i1_post]; ring, h, i1_post, hr, x_post,
            List.take_add_one, List.flatMap_append, List.getElem?_eq_getElem (by omega)]
          simp [a_post, hw, leBytes]
        · rw [s_post2, s2_post, s1_post, Array.val_to_slice, List.getElem!_setSlice!_suffix _ _ _ _ (by simp; omega), hz]
    · rename_i hlt
      have hk4 : it.count.val = 4 := by omega
      rw [hk4, List.take_of_length_le (show v.val.length ≤ 4 by omega)] at hr
      have hdrop : r.val.drop 32 = [0#u8] := by
        rw [List.drop_eq_getElem_cons (show 32 < r.val.length by simp), ← getElem!_pos,
          hz, List.drop_eq_nil_of_le (by simp)]
      have hbytes := List.take_append_drop 32 r.val
      rw [hdrop, show 32 = 8 * 4 by decide, hr] at hbytes
      have h8 : ∀ c ∈ v.val.map leBytes, c.length = 8 := by simp [leBytes]
      suffices hh : leNat r.val = wordsNat v.val by simpa [WP.spec_ok] using hh
      rw [← hbytes, show ∀ l : List U8, leNat (l ++ [0#u8]) = leNat l by
        intro l; simp [leNat, Nat.ofDigits_append, Nat.ofDigits], List.flatMap_def,
        leNat_flatten _ h8, wordsNat, List.map_map]
      congr 1
      apply List.map_congr_left
      exact fun w _ => leNat_toLEBytes w
  · exact ⟨hV, hi, by simp [hk], by simp [hk], rfl⟩

theorem nonzero_u8_spec (x : U8) :
    p256.nonzero_u8 x ⦃ r => r.val = if x.val = 0 then 0 else 1 ⦄ := by
  unfold p256.nonzero_u8
  simp only [core.num.U8.wrapping_neg, opaque_u8, lift, bind_ok]
  step as ⟨y, _, hy⟩
  have h : ∀ v : BitVec 8, ((v ||| -v) >>> (7 : Nat)).toNat = if v.toNat = 0 then 0 else 1 := by decide +kernel
  rw [← UScalar.bv_toNat y, hy]
  exact h x.bv

end rind.armv7.nist
