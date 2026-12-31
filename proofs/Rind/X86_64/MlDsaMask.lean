module
public import Rind.X86_64.MlDsaExpandS
@[expose] public section

/-!
# ML-DSA's `ExpandMask` on x86_64

`squeeze_masks` squeezes each mask polynomial's 5 SHAKE256 blocks from its seed
`ρ'' ‖ IntegerToBytes(κ + r, 2)`, up to 8 lanes at once (`MasksAt`), and
`unpack_masks` unpacks the first `32 (1 + bitlen (γ₁ - 1))` bytes of `ℓ` of them
as `unpack_z` does a signature's `z`: together, FIPS 204's `ExpandMask`
(Algorithm 34).
-/

open Aeneas Aeneas.Std Result rind.spec rind.spec.mldsa

namespace rind.x86_64

open rind.x86_64.mldsa

namespace MlDsaMask

open rind.Loop MlDsaRoutines MlDsaPack MlDsaBall MlDsaExpand MlDsaExpandS

/-- `IntegerToBytes(x, 2)` of a `u16`, as `to_le_bytes` writes it. -/
theorem le16_u16 (x : U16) :
    ((x.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8)).map (·.bv)) = integerToBytes x.val 2 := by
  have hc : x.bv.toNat = x.val := UScalar.bv_toNat x
  rw [BitVec.toLEBytes, BitVec.toLEBytes, BitVec.toLEBytes]
  simp only [integerToBytes, List.map_cons, List.map_nil,
    List.range_succ, List.range_zero, List.nil_append, List.map_append]
  refine List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_, rfl⟩⟩
  · apply BitVec.eq_of_toNat_eq
    show (BitVec.setWidth 8 x.bv).toNat = (BitVec.ofNat 8 (x.val / 256 ^ 0)).toNat
    rw [BitVec.toNat_setWidth, hc, BitVec.toNat_ofNat]
    simp
  · apply BitVec.eq_of_toNat_eq
    show (BitVec.setWidth 8 (BitVec.setWidth (16 - 8) (x.bv >>> 8))).toNat =
      (BitVec.ofNat 8 (x.val / 256 ^ 1)).toNat
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hc, BitVec.toNat_ofNat]
    have := x.hBounds
    simp only [Nat.shiftRight_eq_div_pow]
    omega

/-- The seeds loop writes lane `n`'s seed `ρ'' ‖ IntegerToBytes(κ + n, 2)`. -/
theorem seeds_loop_spec (rho : Std.Array U8 64#usize) (kappa : U16)
    (iter : core.ops.range.Range Usize) (he : iter.end.val = 8) (hs : iter.start.val = 0)
    (seeds : Std.Array (Std.Array U8 66#usize) 8#usize) :
    mid.mldsa.squeeze_masks_loop iter rho kappa seeds ⦃ r =>
      ∀ n < 8, bv (r.val[n]!).val = seedS (bv rho.val) ((kappa.val + n) % 65536) ⦄ := by
  unfold mid.mldsa.squeeze_masks_loop
  apply range_loop' (σ := Std.Array (Std.Array U8 66#usize) 8#usize) 8
    (fun t (g : Std.Array (Std.Array U8 66#usize) 8#usize) =>
      ∀ n < t, bv (g.val[n]!).val = seedS (bv rho.val) ((kappa.val + n) % 65536)) _ _ _
    iter seeds he (by omega) (by rw [hs]; intro n hn; omega)
  rintro it g he' hs' hinv
  unfold mid.mldsa.squeeze_masks_loop.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    step*
    refine ⟨by rw [he1]; exact he', hst, by omega, fun n hn => ?_⟩
    have hgl : g.val.length = 8 := g.property
    rw [index_mut_back2_post, Std.Array.set_val_eq, list_set_getElem! _ _ _ (by
      rw [index_mut_back_post, Std.Array.set_val_eq, List.length_set, hgl]; omega)]
    by_cases hn' : it.start.val = n
    · rw [ite_eq_left hn']
      subst hn'
      have ha2 : a2 = index_mut_back1 s2 := by
        rw [a2_post, index_mut_back_post]; simp
      have hv : (index_mut_back3 s5).val = (a.val.setSlice! 0 rho.val).setSlice! 64 a3.val := by
        rw [s3_post2, ha2, s_post2, s2_post, s1_post, s5_post, s4_post]; simp
      rw [hv, seedS_bytes _ _ _ a.property rho.property a3.property, a3_post, seedS]
      congr 1
      rw [bv, le16_u16]
      congr 1
      have hi : i.val = it.start.val := by rw [i_post, UScalar.cast_val_eq]; simp; omega
      rw [i1_post, core.num.U16.wrapping_add_val_eq, hi, UScalar.size,
        show (2 : ℕ) ^ UScalarTy.U16.numBits = 65536 from rfl]
    · rw [ite_eq_right hn', index_mut_back_post, Std.Array.set_val_eq, list_set_getElem! _ _ _ (by rw [hgl]; omega),
        ite_eq_right hn']
      exact hinv n (by omega)
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.spec_ok]
    have : it.start.val = 8 := by omega
    rw [this] at hinv
    exact hinv

/-- The unpack loop reads the first `ZP` bytes of each of the `L` lanes from `first` as
`BitUnpack(·, γ₁ - 1, γ₁)`. -/
theorem unpack_loop_spec (hcpu : MlDsaRoutines.Simd) {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (bits : U32) (ZP : Usize)
    (hbits : P.GAMMA1_BITS = ok bits) (hb : bits.val = 17 ∨ bits.val = 19)
    (hZP : P.Z_PACKED = ok ZP) (hZPv : ZP.val = 32 * (bits.val + 1))
    (buf : Std.Array (Std.Array U8 680#usize) 8#usize) (first : Usize) (L : ℕ) (hL : first.val + L ≤ 8)
    (iter : core.ops.range.Range Usize) (he : iter.end.val = L) (hs : iter.start.val = 0)
    (y : Slice Coeffs) (hy : y.length = L) :
    mid.mldsa.unpack_masks_loop P iter buf first y ⦃ r => r.length = L ∧ ∀ n < L, ∀ i < 256,
      ((r.val[n]!).val[i]!).val =
        (bitUnpack ((bv (buf.val[first.val + n]!).val).take ZP.val) (2 ^ bits.val - 1) (2 ^ bits.val))[i]! ⦄ := by
  have hbl : bitlen (2 ^ bits.val - 1 + 2 ^ bits.val) = bits.val + 1 := by
    rcases hb with e | e <;> rw [e] <;> decide
  unfold mid.mldsa.unpack_masks_loop
  apply range_loop' (σ := Slice Coeffs) L
    (fun t (g : Slice Coeffs) => g.length = L ∧ ∀ n < t, ∀ i < 256, ((g.val[n]!).val[i]!).val =
        (bitUnpack ((bv (buf.val[first.val + n]!).val).take ZP.val) (2 ^ bits.val - 1) (2 ^ bits.val))[i]!) _ _ _
    iter y he (by omega) ⟨hy, by rw [hs]; intro n hn; omega⟩
  rintro it g he' hs' ⟨hgl, hinv⟩
  unfold mid.mldsa.unpack_masks_loop.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    step*
    simp only [hZP, bind_ok]
    step as ⟨sl, hsl1, hsl2⟩
    case h => simp; omega
    step with unpack_z_spec hcpu P bits hbits hb mp sl (by rw [hsl2, hZPv]) as ⟨mp1, hmp1⟩
    refine ⟨by rw [he1]; exact he', hst, by omega, by rw [index_mut_back_post]; simp [hgl],
      fun n hn m hm => ?_⟩
    rw [index_mut_back_post, Slice.set_val_eq, list_set_getElem! _ _ _ (by
      simp only [Slice.length] at hgl; omega)]
    by_cases hn' : it.start.val = n
    · rw [ite_eq_left hn', hmp1 m hm]
      have hsb : (bv (buf.val[first.val + n]!).val).take ZP.val = sl.val.map (·.bv) := by
        rw [hsl1, ← hn', ← i_post, getElem!_pos buf.val i.val (by simp; omega), ← a_post]
        simp [List.slice, bv, List.map_take]
      rw [hsb, bitUnpack_leNat _ _ _ _ hm, hbl, mul_comm m]
      push_cast
      rfl
    · rw [ite_eq_right hn']
      exact hinv n (by omega) m hm
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.spec_ok]
    have : it.start.val = L := by omega
    rw [this] at hinv
    exact ⟨hgl, hinv⟩

/-- Lanes `first, …, first + L - 1` of `masks` hold `ExpandMask`'s SHAKE256
output for the nonces from `κ`. -/
def MasksAt (rho : List Byte) (κ : ℕ) (masks : Std.Array (Std.Array U8 680#usize) 8#usize) (first L : ℕ) : Prop :=
  ∀ r < L, bv (masks.val[first + r]!).val = rind.spec.shake256 (seedS rho (κ + r)) 680

/-- `squeeze_masks` squeezes the masks of `lanes` nonces from `κ`, for `κ + lanes ≤ 2 ^ 16`. -/
theorem squeeze_masks_spec (h : RunsSha3) (rho : Std.Array U8 64#usize) (kappa : U16) (lanes : Usize)
    (hl : 1 ≤ lanes.val ∧ lanes.val ≤ 8) (hk : kappa.val + lanes.val ≤ 2 ^ 16)
    (masks : Std.Array (Std.Array U8 680#usize) 8#usize) :
    mid.mldsa.squeeze_masks rho kappa lanes masks ⦃ m => MasksAt (bv rho.val) kappa.val m 0 lanes.val ⦄ := by
  unfold mid.mldsa.squeeze_masks
  step with seeds_loop_spec rho kappa { start := 0#usize, «end» := 8#usize } rfl rfl _ as ⟨seeds1, hseeds⟩
  step as ⟨sd, hsd, hsdl⟩
  step with shake8x_new_spec h 136#usize (by decide) (LEN := 66#usize) (by decide) sd
    ⟨by rw [hsdl]; exact hl.1, by rw [hsdl]; exact hl.2⟩ as ⟨xof, hxl, hx⟩
  step with shake8x_squeeze_spec h (N := 680#usize) (by decide) (by decide) xof _ 0 hx _
    as ⟨xof1, buf1, hx1l, hx1, hbuf⟩
  intro r hr
  have hs : bv (sd.val[r]!).val = seedS (bv rho.val) (kappa.val + r) := by
    rw [hsd, Std.Array.val_to_slice, List.getElem!_slice _ _ _ _ ⟨by rw [seeds1.property]; scalar_tac, by omega⟩,
      Nat.zero_add, hseeds r (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [Nat.zero_add, hbuf r (by rw [hxl, hsdl]; exact hr), Nat.mul_zero, Nat.zero_add, List.drop_zero, hs]
  unfold rind.spec.shake256
  rfl

/-- `unpack_masks` writes FIPS 204's `ExpandMask(ρ'', κ)` (Algorithm 34) into
the first `ℓ` polynomials of `y`, from the `ℓ` lanes that hold its SHAKE256
output. -/
theorem unpack_masks_spec (h : RunsSha3) {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig)
    (L : Usize) (bits : U32) (ZP : Usize) (hL : P.L = ok L)
    (hbits : P.GAMMA1_BITS = ok bits) (hb : bits.val = 17 ∨ bits.val = 19)
    (hZP : P.Z_PACKED = ok ZP) (hZPv : ZP.val = 32 * (bits.val + 1))
    (rho : List Byte) (κ : ℕ) (masks : Std.Array (Std.Array U8 680#usize) 8#usize) (first : Usize)
    (hf : first.val + L.val ≤ 8) (hm : MasksAt rho κ masks first.val L.val)
    (y : Slice Coeffs) (hy : y.length = L.val) (p : Params) (hpl : p.ℓ = L.val)
    (hγ : p.γ₁ = 2 ^ bits.val) :
    mid.mldsa.unpack_masks P masks first y ⦃ y' => y'.length = L.val ∧ ∀ r < L.val, ∀ i < 256,
      ((y'.val[r]!).val[i]!).val = ((expandMask p rho κ)[r]!)[i]! ⦄ := by
  unfold mid.mldsa.unpack_masks
  simp only [hL, bind_ok]
  refine WP.spec_mono (unpack_loop_spec h.mldsa P bits ZP hbits hb hZP hZPv masks first L.val hf
    { start := 0#usize, «end» := L } rfl rfl y hy) fun y' ⟨hy'l, hy'⟩ => ⟨hy'l, fun r hr i hi => ?_⟩
  rw [hy' r hr i hi]
  have hc : 32 * (1 + bitlen (p.γ₁ - 1)) = ZP.val := by
    rcases hb with e | e <;> rw [hγ, hZPv, e] <;> decide
  have he : (expandMask p rho κ)[r]! =
      bitUnpack (rind.spec.shake256 (seedS rho (κ + r)) ZP.val) (2 ^ bits.val - 1) (2 ^ bits.val) := by
    unfold expandMask
    dsimp only
    rw [getElem!_pos _ r (by simp; omega), List.getElem_map, List.getElem_range, hc, H,
      ← seedS, hγ]
  have hZ : ZP.val ≤ 680 := by rw [hZPv]; omega
  rw [he, hm r hr, shake256_take _ _ _ hZ]

end MlDsaMask

end rind.x86_64
