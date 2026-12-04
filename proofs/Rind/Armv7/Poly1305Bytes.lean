import Rind.Armv7.Funs
import Rind.Bytes
import Rind.Armv7.Poly1305Encoding

open Aeneas Aeneas.Std Result

namespace rind.armv7.poly1305
open low.arm.poly1305_arm
open core.iter.range

/-- The possibly unaligned 32-bit load in the key and message decoders
reads the first four bytes of its slice in little-endian order. -/
@[step] theorem load32_spec (s : Slice U8) (h : 4 ≤ s.val.length) :
    load32 s ⦃ x => x.val = rind.spec.poly1305.leNum ((s.val.take 4).map U8.bv) ⦄ := by
  obtain ⟨a,b,c,d,tail,hs⟩ : ∃ a b c d tail, s.val = a :: b :: c :: d :: tail := by
    generalize s.val = xs at h ⊢
    rcases xs with _ | ⟨a,xs⟩ <;> simp_all
    rcases xs with _ | ⟨b,xs⟩ <;> simp_all
    rcases xs with _ | ⟨c,xs⟩ <;> simp_all
    rcases xs with _ | ⟨d,xs⟩ <;> simp_all
  unfold load32
  step with Slice.index_usize_spec s 0#usize (by simp; omega) as ⟨v0, hv0⟩
  step with Slice.index_usize_spec s 1#usize (by simp; omega) as ⟨v1, hv1⟩
  step with Slice.index_usize_spec s 2#usize (by simp; omega) as ⟨v2, hv2⟩
  step with Slice.index_usize_spec s 3#usize (by simp; omega) as ⟨v3, hv3⟩
  simp only [core.num.U32.from_le_bytes, UScalar.val, BitVec.toNat_cast,
    rind.spec.toNat_fromLEBytes, rind.spec.poly1305.leNum]
  congr 1
  simp_all [Std.Array.make, Std.Array.from_val]

private abbrev Words := U32 × U32 × U32 × U32 × U32

/-- A round of the carry chain, including the reduction of 2^130 to 5. -/
private def carryWords : Words → Words
  | (a, b, c, d, e) =>
    let b' := b.bv + (a.bv >>> 26)
    let c' := c.bv + (b' >>> 26)
    let d' := d.bv + (c' >>> 26)
    let e' := e.bv + (d' >>> 26)
    (⟨(a.bv &&& (0x3ffffff : BitVec 32)) + (5 : BitVec 32)*(e' >>> 26)⟩, ⟨b' &&& (0x3ffffff : BitVec 32)⟩,
     ⟨c' &&& (0x3ffffff : BitVec 32)⟩, ⟨d' &&& (0x3ffffff : BitVec 32)⟩, ⟨e' &&& (0x3ffffff : BitVec 32)⟩)

private def carryFrom (i : I32) : Words → Result Words
  | (a, b, c, d, e) => freeze_loop { start := i, «end» := 3#i32 } a b c d e

private theorem carries (x : Words) :
    carryFrom 0#i32 x = ok (carryWords (carryWords (carryWords x))) := by
  have next (i j : I32) (x : Words)
      (h : core.iter.range.IteratorRange.next core.iter.range.StepI32
        { start := i, «end» := 3#i32 } =
        ok (some i, { start := j, «end» := 3#i32 })) :
      carryFrom i x = carryFrom j (carryWords x) := by
    obtain ⟨a,b,c,d,e⟩ := x
    have hb : freeze_loop.body { start := i, «end» := 3#i32 } a b c d e =
        ok (ControlFlow.cont ({ start := j, «end» := 3#i32 }, carryWords (a,b,c,d,e))) := by
      have shift (v : U32) : (v >>> 26#i32) = ok (⟨v.bv >>> (26 : Nat)⟩ : U32) := by rfl
      simp only [freeze_loop.body, h, shift, lift, bind_ok]
      rfl
    unfold carryFrom freeze_loop
    conv_lhs => unfold loop
    simp only [hb, bind_ok]
  have one : (1#usize).val = 1 := by simp
  rw [next 0#i32 1#i32 _, next 1#i32 2#i32 _, next 2#i32 3#i32 _]
  all_goals try (simp [core.iter.range.IteratorRange.next, core.iter.range.StepI32, core.iter.range.IScalarStep,
    liftFun2, liftFun1, core.cmp.impls.PartialOrdI32.lt, core.clone.impls.CloneI32.clone,
    core.iter.range.IScalarStep.forward_checked, I32.max_eq, one])
  · generalize carryWords (carryWords (carryWords x)) = y
    obtain ⟨a,b,c,d,e⟩ := y
    unfold carryFrom freeze_loop
    conv_lhs => unfold loop
    simp [freeze_loop.body, core.iter.range.IteratorRange.next, core.iter.range.StepI32, core.iter.range.IScalarStep,
      liftFun2, liftFun1, core.cmp.impls.PartialOrdI32.lt, core.clone.impls.CloneI32.clone,
      core.iter.range.IScalarStep.forward_checked, I32.max_eq, one]

private def digits : Words → Limbs
  | (a,b,c,d,e) => ⟨a.val, b.val, c.val, d.val, e.val⟩

private def loose (x : Limbs) : Prop :=
  x.a < 2^28 ∧ x.b < 2^28 ∧ x.c < 2^28 ∧ x.d < 2^28 ∧ x.e < 2^28

private theorem mask_val (a : BitVec 32) : (a &&& (0x3ffffff : BitVec 32)).toNat = a.toNat % 2^26 := by
  have h : a &&& (0x3ffffff : BitVec 32) = (a.setWidth 26).setWidth 32 := by bv_decide
  rw [h]
  simp [BitVec.toNat_setWidth]
  omega

private theorem carryWords_digits (x : Words) (h : loose (digits x)) :
    digits (carryWords x) = (digits x).carry := by
  obtain ⟨a,b,c,d,e⟩ := x
  rcases h with ⟨ha,hb,hc,hd,he⟩
  change a.bv.toNat < 2^28 at ha
  change b.bv.toNat < 2^28 at hb
  change c.bv.toNat < 2^28 at hc
  change d.bv.toNat < 2^28 at hd
  change e.bv.toNat < 2^28 at he
  simp only [digits, carryWords, Limbs.carry, UScalar.val, mask_val, BitVec.toNat_add,
    BitVec.toNat_mul, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Limbs.mk.injEq]
  norm_num at ha hb hc hd he ⊢
  have fits (x : Nat) (hx : x < 4294967296) : x % 4294967296 = x := Nat.mod_eq_of_lt hx
  simp only [Nat.mod_eq_of_lt (by omega : b.val + a.val / 67108864 < 4294967296)]
  repeat rw [fits _ (by omega)]
  simp only [and_self, eq_self]

private theorem carry_loose {x : Limbs} (h : loose x) : loose x.carry := by
  rcases h with ⟨ha,hb,hc,hd,he⟩
  simp only [loose, Limbs.carry]
  omega

/-- All additions in the translated three-pass carry loop fit in u32. -/
theorem freeze_carries (a b c d e : U32)
    (h : loose ⟨a.val, b.val, c.val, d.val, e.val⟩) :
    freeze_loop { start := 0#i32, «end» := 3#i32 } a b c d e ⦃ w =>
      digits w = (Limbs.mk a.val b.val c.val d.val e.val).carry.carry.carry ⦄ := by
  change carryFrom 0#i32 (a,b,c,d,e) ⦃ w => _ ⦄
  rw [carries]
  simp only [WP.spec_ok]
  have h1 := carryWords_digits (a,b,c,d,e) h
  have h2 := carryWords_digits (carryWords (a,b,c,d,e)) (by rw [h1]; exact carry_loose h)
  rw [carryWords_digits _ (by rw [h2,h1]; exact carry_loose (carry_loose h)), h2,h1]
  rfl

private def selectWords : Words → Words
  | (a,b,c,d,e) =>
    let mask : BitVec 32 := 0x3ffffff
    let y₀ := a.bv + 5
    let y₁ := b.bv + (y₀ >>> 26)
    let y₂ := c.bv + (y₁ >>> 26)
    let y₃ := d.bv + (y₂ >>> 26)
    let y₄ := e.bv + (y₃ >>> 26)
    let swap := -(y₄ >>> 26)
    let sel (x y : BitVec 32) := (((y &&& mask) ^^^ x) &&& swap) ^^^ x
    (⟨sel a.bv y₀⟩, ⟨sel b.bv y₁⟩, ⟨sel c.bv y₂⟩, ⟨sel d.bv y₃⟩, ⟨sel e.bv y₄⟩)

private def evenWords (r : Fe1305x2) : Words :=
  have len : r.v.val.length = 12 := r.v.property
  (r.v.val[0]'(by omega), r.v.val[2]'(by omega), r.v.val[4]'(by omega),
   r.v.val[6]'(by omega), r.v.val[8]'(by omega))

private theorem even_set (v : Std.Array U32 12#usize) (a b c d e : U32) :
    evenWords ⟨((((v.set 0#usize a).set 2#usize b).set 4#usize c).set 6#usize d).set 8#usize e⟩ =
      (a,b,c,d,e) := by
  have len : v.val.length = 12 := v.property
  simp [evenWords, Std.Array.set_val_eq, len]

/-- The translated final subtraction selects the reduced lane with a mask. -/
theorem freeze_words (r : Fe1305x2) : freeze r ⦃ out =>
    evenWords out =
      selectWords (carryWords (carryWords (carryWords (evenWords r)))) ⦄ := by
  have len : r.v.val.length = 12 := r.v.property
  unfold freeze
  step with Array.index_usize_spec r.v 0#usize (by simp [len]) as ⟨w₀, ha⟩
  step with Array.index_usize_spec r.v 2#usize (by simp [len]) as ⟨b, hb⟩
  step with Array.index_usize_spec r.v 4#usize (by simp [len]) as ⟨c, hc⟩
  step with Array.index_usize_spec r.v 6#usize (by simp [len]) as ⟨d, hd⟩
  step with Array.index_usize_spec r.v 8#usize (by simp [len]) as ⟨e, he⟩
  have hstart : evenWords r = (w₀,b,c,d,e) := by
    simp only [evenWords, ha, hb, hc, hd, he]
  have loop_eq := carries (w₀,b,c,d,e)
  change freeze_loop _ w₀ b c d e = _ at loop_eq
  simp only [loop_eq, bind_ok]
  generalize hg : carryWords (carryWords (carryWords (w₀,b,c,d,e))) = ys
  obtain ⟨a',b',c',d',e'⟩ := ys
  have shift (v : U32) : (v >>> 26#i32) = ok (⟨v.bv >>> (26 : Nat)⟩ : U32) := by rfl
  simp only [shift, lift, bind_ok]
  step*
  rw [hstart, hg]
  rw [a4_post, a3_post, a2_post, a1_post, a_post, even_set]
  simp only [selectWords, core.num.U32.wrapping_sub, UScalar.wrapping_sub]
  rfl

private def packWide : Words → BitVec 160
  | (a,b,c,d,e) => a.bv.setWidth 160 + 0x4000000*b.bv.setWidth 160 +
      0x10000000000000*c.bv.setWidth 160 + 0x40000000000000000000*d.bv.setWidth 160 + 0x100000000000000000000000000*e.bv.setWidth 160

private theorem packWide_val (x : Words) : (packWide x).toNat = (digits x).value := by
  obtain ⟨⟨a⟩,⟨b⟩,⟨c⟩,⟨d⟩,⟨e⟩⟩ := x
  have := a.isLt
  have := b.isLt
  have := c.isLt
  have := d.isLt
  have := e.isLt
  simp only [packWide, digits, Limbs.value, UScalar.val, BitVec.toNat_add, BitVec.toNat_mul,
    BitVec.toNat_setWidth]
  norm_num [UScalarTy.numBits] at *
  omega

set_option maxRecDepth 8192 in
private theorem select_packed (a b c d e : BitVec 32) (ha : a < 67108864) (hb : b < 67108864)
    (hc : c < 67108864) (hd : d < 67108864) (he : e < 67108864) :
    let x : Words := (⟨a⟩, ⟨b⟩, ⟨c⟩, ⟨d⟩, ⟨e⟩)
    packWide (selectWords x) = if packWide x < (0x3fffffffffffffffffffffffffffffffb : BitVec 160)
      then packWide x else packWide x - 0x3fffffffffffffffffffffffffffffffb := by
  dsimp only [packWide, selectWords, UScalarTy.numBits]
  bv_decide

private theorem select_value (x : Words)
    (hn : (digits x).a < 2^26 ∧ (digits x).b < 2^26 ∧ (digits x).c < 2^26 ∧
      (digits x).d < 2^26 ∧ (digits x).e < 2^26) :
    (digits (selectWords x)).value = (digits x).value % rind.spec.poly1305.p := by
  have hp : (packWide (selectWords x)) =
      if packWide x < (0x3fffffffffffffffffffffffffffffffb : BitVec 160) then packWide x else packWide x - 0x3fffffffffffffffffffffffffffffffb := by
    obtain ⟨⟨a⟩,⟨b⟩,⟨c⟩,⟨d⟩,⟨e⟩⟩ := x
    exact select_packed a b c d e hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2
  have hx : (digits x).value < 2^130 := by
    rcases hn with ⟨ha,hb,hc,hd,he⟩
    unfold Limbs.value
    omega
  rw [← packWide_val, hp]
  have prime : (0x3fffffffffffffffffffffffffffffffb : BitVec 160).toNat = rind.spec.poly1305.p := by decide
  split <;> rename_i h
  · rw [BitVec.lt_def, prime, packWide_val] at h
    rw [packWide_val, Nat.mod_eq_of_lt h]
  · rw [BitVec.toNat_sub_of_le (show (0x3fffffffffffffffffffffffffffffffb : BitVec 160) ≤ packWide x from Nat.le_of_not_gt h), prime, packWide_val]
    rw [BitVec.lt_def, prime, packWide_val] at h
    rw [Nat.mod_eq_sub_mod (by omega : rind.spec.poly1305.p ≤ (digits x).value),
      Nat.mod_eq_of_lt]
    unfold rind.spec.poly1305.p at *
    omega

/-- Freezing the sum of two 27-bit lanes returns the canonical residue. -/
theorem freeze_spec (r : Fe1305x2) (h : loose (digits (evenWords r))) :
    freeze r ⦃ out => (digits (evenWords out)).value =
      (digits (evenWords r)).value % rind.spec.poly1305.p ⦄ := by
  step with freeze_words r as ⟨out, hout⟩
  let x := digits (evenWords r)
  have h1 := carryWords_digits (evenWords r) h
  have h2 := carryWords_digits (carryWords (evenWords r)) (by rw [h1]; exact carry_loose h)
  have h3 := carryWords_digits (carryWords (carryWords (evenWords r)))
    (by rw [h2,h1]; exact carry_loose (carry_loose h))
  rw [h2,h1] at h3
  obtain ⟨ha,hb,hc,hd,he⟩ := h
  rw [hout, select_value _ (by rw [h3]; exact x.carry_three ha hb hc hd he), h3]
  exact (x.carry.carry.carry_mod.trans (x.carry.carry_mod.trans x.carry_mod))

end rind.armv7.poly1305
