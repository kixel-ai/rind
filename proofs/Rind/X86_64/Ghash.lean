module
public import Rind.X86_64.Aes.Funs
public import Rind.GcmSpec
public import Rind.ValeBytes
public import Rind.Aes
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd

namespace rind.x86_64
open rind.x86_64.aes

/-- `u128_to_m128i` keeps `v`'s bits, its halves rejoined. -/
theorem u128_to_m128i_eq (v : Std.U128) : low.x86_64.ghash.u128_to_m128i v = ok v.bv := by
  have h64 : (64#i32).val ≥ 0 := by decide
  have t64 : (64#i32).toNat = 64 := by decide
  simp only [low.x86_64.ghash.u128_to_m128i, HShiftRight.hShiftRight, UScalar.shiftRight_IScalar, h64,
    ite_true, t64, UScalar.shiftRight, lift, UScalar.hcast, core.core_arch.x86.sse2._mm_set_epi64x, bind_ok]
  simp only [UScalarTy.numBits, show 64 < 128 by decide, ite_true, bind_ok, IScalarTy.numBits]
  congr 1
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append]
  by_cases h : i < 64
  · simp [h, hi]
  · simp [h, hi, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]

theorem swap_lanes (x : BitVec 128) :
    ofLanes32 (fun i => lane32 x ((78#i32).bv.toNat / 4 ^ i % 4)) = swap x := by
  have : (78#i32).bv.toNat = 78 := by decide
  simp only [ofLanes32, lane32, swap, lo, hi, this]
  norm_num
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

/-- `shift_key` is `skBV`, its carry a mask. -/
theorem shift_key_eq (h : Std.U128) : low.x86_64.ghash.shift_key h = ok ⟨skBV h.bv⟩ := by
  have p127 : (127#i32).val ≥ 0 := by decide
  have p1 : (1#i32).val ≥ 0 := by decide
  have t127 : (127#i32).toNat = 127 := by decide
  have t1 : (1#i32).toNat = 1 := by decide
  have p64 : (64#i32).val ≥ 0 := by decide
  have t64 : (64#i32).toNat = 64 := by decide
  simp only [low.x86_64.ghash.shift_key, HShiftRight.hShiftRight, UScalar.shiftRight_IScalar, p127, t127,
    UScalar.shiftRight, HShiftLeft.hShiftLeft, UScalar.shiftLeft_IScalar, p1, t1, UScalar.shiftLeft, ite_true,
    UScalarTy.numBits, show 127 < 128 by decide, show 1 < 128 by decide, lift, bind_ok,
    p64, t64, show 64 < 128 by decide, low.ct.opaque, U64.Insts.RindLowCtOpaque.opaque, low.ct.opaque_u64]
  refine congrArg ok (UScalar.eq_of_val_eq (congrArg BitVec.toNat ?_))
  have hx : low.x86_64.ghash.GF128_X_INVERSE.bv = 0xc2000000_00000000_00000000_00000001#128 := by
    unfold low.x86_64.ghash.GF128_X_INVERSE; rfl
  -- The carry's mask, hidden as a word and then doubled to a block.
  let wide (c : BitVec 128) : BitVec 128 :=
    (0#64 - c.setWidth 64).setWidth 128 <<< 64 ||| (0#64 - c.setWidth 64).setWidth 128
  have mask (v : BitVec 128) : v <<< 1 ^^^ (wide (v >>> 127) &&& 0xc2000000_00000000_00000000_00000001#128) =
      skBV v := by
    have carry : v >>> 127 = if v.getLsbD 127 then 1#128 else 0#128 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_ushiftRight]
      by_cases h0 : i = 0
      · subst h0; cases v.getLsbD 127 <;> rfl
      · rw [BitVec.getLsbD_of_ge v _ (by omega)]
        cases v.getLsbD 127 <;> simp [h0]
    have on : wide 1#128 &&& 0xc2000000_00000000_00000000_00000001#128 =
        0xc2000000_00000000_00000000_00000001#128 := by decide
    have off : wide 0#128 &&& 0xc2000000_00000000_00000000_00000001#128 = 0 := by decide
    rw [skBV, carry]
    cases v.getLsbD 127
    · simp only [Bool.false_eq_true, ite_false, off]
    · simp only [ite_true, on]
  simp only [UScalar.bv_xor, UScalar.bv_and, UScalar.bv_or, core.num.U64.wrapping_sub_bv_eq, UScalar.cast_bv_eq, hx]
  exact mask h.bv

theorem lane64_0 (x : BitVec 128) : lane64 x 0 = lo x := rfl
theorem lane64_1 (x : BitVec 128) : lane64 x 1 = hi x := rfl

theorem xor_zero' {n : Nat} (x : BitVec n) : x ^^^ (0 : BitVec n) = x := BitVec.xor_zero

/-! ## The GHASH key powers, `ClmulTable` and `AvxKernel::new` -/

/-- The key `h`'s powers, H^8 down to H, as `ClmulTable::new` stores them. -/
def clmulPowers (h : BitVec 128) : low.x86_64.ghash.Clmul :=
  Std.Array.make 8#usize ((ghashPowers h).reverse.map storeBytes) (by simp [ghashPowers])

theorem from_le_bytes_bv (b : Std.Array U8 16#usize) : (core.num.U128.from_le_bytes b).bv = loadBytes b.val := by
  simp only [core.num.U128.from_le_bytes, loadBytes, leBytesToQuad32]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

theorem to_le_bytes_eq (v : U128) : core.num.U128.to_le_bytes v = storeBytes v.bv := by
  simp only [core.num.U128.to_le_bytes, storeBytes, toLEBytes_eq]

theorem load_eq (b : Std.Array Std.U8 16#usize) : low.x86_64.aes.load b = ok (loadBytes b.val) := by
  simp only [low.x86_64.aes.load, lift, bind_ok, u128_to_m128i_eq, from_le_bytes_bv]

theorem decode_store (x : BitVec 128) : decodeKeyBlock (storeBytes x) = x := load_store x

theorem store_decode (x : Std.Array U8 16#usize) : storeBytes (decodeKeyBlock x) = x := by
  apply Std.Array.ext
  simp only [storeBytes, decodeKeyBlock, Std.Array.from_val, leQuad32ToBytes_leBytesToQuad32' (x.val.map U8.bv) (by simp),
    List.map_map, Function.comp_def]
  exact List.map_id _

theorem decode_stored (xs : List (BitVec 128)) :
    (xs.map storeBytes).map decodeKeyBlock = xs := by
  simp [List.map_map, Function.comp_def, decode_store]

theorem store_eq (v : BitVec 128) : low.x86_64.aes.store v = ok (storeBytes v) := by
  have h64 : (64#i32).val ≥ 0 := by decide
  have t64 : (64#i32).toNat = 64 := by decide
  simp only [low.x86_64.aes.store, core.core_arch.x86_64.sse2._mm_cvtsi128_si64,
    core.core_arch.x86.sse2._mm_unpackhi_epi64, lift, IScalar.hcast, core.convert.num.FromU128U64.from,
    HShiftLeft.hShiftLeft, UScalar.shiftLeft_IScalar, h64, ite_true, t64, UScalar.shiftLeft, bind_ok,
    UScalarTy.numBits, show 64 < 128 by decide]
  have e : ((((lane64 (lane64 v 1 ++ lane64 v 1) 0).signExtend 64).setWidth 128).shiftLeft 64 |||
      ((lane64 v 0).signExtend 64).setWidth 128 : BitVec 128) = v := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lane64, BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, BitVec.shiftLeft_eq, BitVec.getLsbD_shiftLeft]
    by_cases h : i < 64
    · simp [h, hi]
    · simp [h, hi, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega, show i - 64 < 128 by omega]
  have hbv : ∀ x : BitVec 64, U64.bv (UScalar.mk x) = x := fun _ => rfl
  have hor : ∀ x y : BitVec 128, (@UScalar.mk .U128 x ||| @UScalar.mk .U128 y) = @UScalar.mk .U128 (x ||| y) :=
    fun _ _ => rfl
  simp only [hbv, hor, e]
  simp only [core.num.U128.to_le_bytes, storeBytes, toLEBytes_eq]

/-- The GHASH key powers in the layout Vale reads, from the key `h` and its
powers `p`, H first. -/
def valeHkeys (h : BitVec 128) (p : List (BitVec 128)) : List (BitVec 128) :=
  [p[0]!, p[1]!, h, p[2]!, p[3]!, 0, p[4]!, p[5]!]

theorem kernel_new_eq (h : Std.U128) (p : List (BitVec 128)) (hp : p.length = 8)
    (tok : low.x86_64.cpu.HaveAvxMovbeForAesGcm) :
    low.x86_64.aes_gcm_avx.AvxKernel.new
        (Std.Array.make 8#usize (p.reverse.map storeBytes) (by simp [hp])) h tok =
      ok { hkeys := Std.Array.make 8#usize ((valeHkeys h.bv p).map storeBytes) (by simp [valeHkeys]), token := tok } := by
  unfold low.x86_64.aes_gcm_avx.AvxKernel.new low.x86_64.ghash.Clmul.vale_hkeys
  match p, hp with
  | [p0, p1, p2, p3, p4, p5, p6, p7], _ =>
  simp [Std.Array.index_usize, valeHkeys, core.num.U128.to_le_bytes, lift, storeBytes, toLEBytes_eq]
  rfl

/-- `AvxKernel::new` lays `h`'s powers out as Vale reads them. -/
theorem kernel_new_clmulPowers (h : Std.U128) (tok : low.x86_64.cpu.HaveAvxMovbeForAesGcm) :
    low.x86_64.aes_gcm_avx.AvxKernel.new (clmulPowers h.bv) h tok =
      ok { hkeys := Std.Array.make 8#usize ((valeHkeys h.bv (ghashPowers h.bv)).map storeBytes) (by simp [valeHkeys]),
           token := tok } :=
  kernel_new_eq h (ghashPowers h.bv) (by simp [ghashPowers]) tok

/-- rind's GHASH key powers are those `hkeys_reqs_pub` requires of the key `h`. -/
theorem valeHkeys_spec (h : BitVec 128) : hkeysReqsPub (valeHkeys h (ghashPowers h)) h := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := powers_spec h
  unfold hkeysReqsPub
  rw [reverseBytesQuad32_involutive]
  refine ⟨by simp [valeHkeys], ?_, ?_, rfl, ?_, ?_, rfl, ?_, ?_⟩
  · exact p1
  · exact p2
  · exact p3
  · exact p4
  · exact p5
  · exact p6

end rind.x86_64
