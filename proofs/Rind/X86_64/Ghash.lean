module
public import Rind.X86_64.Aes.Funs
public import Rind.GcmSpec
public import Rind.SymCrypt.Clmul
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

theorem poly_carry_mask_bv :
    low.x86_64.ghash.GF128_POLY_CARRY_MASK.bv = 257870231182273679361785313768096399361#128 := by
  unfold low.x86_64.ghash.GF128_POLY_CARRY_MASK; rfl

theorem poly_hi_bv : low.x86_64.ghash.GF128_POLY_HI.bv = 0xc2000000_00000000#128 := by
  unfold low.x86_64.ghash.GF128_POLY_HI; rfl

theorem swap_lanes (x : BitVec 128) :
    ofLanes32 (fun i => lane32 x ((78#i32).bv.toNat / 4 ^ i % 4)) = swap x := by
  have : (78#i32).bv.toNat = 78 := by decide
  simp only [ofLanes32, lane32, swap, lo, hi, this]
  norm_num
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp


theorem add_self_eq {w : Nat} (x : BitVec w) : x + x = x <<< 1 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, pow_one]
  congr 1; omega

theorem carry_mask_bit (k : Nat) : (257870231182273679361785313768096399361#128).getLsbD k =
    (k == 0 || k == 64 || k == 121 || k == 126 || k == 127) := by
  by_cases hk : k < 128
  · interval_cases k <;> decide
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]
    simp only [eq_comm (a := false), Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    omega

set_option maxHeartbeats 4000000 in
theorem big_endian_eq (h : BitVec 128) : low.x86_64.ghash.gf128_big_endian h = ok (skBV h) := by
  simp only [low.x86_64.ghash.gf128_big_endian, core.core_arch.x86.sse2._mm_shuffle_epi32,
    core.core_arch.x86.sse2._mm_srai_epi32, core.core_arch.x86.sse2._mm_add_epi64,
    core.core_arch.x86.sse2._mm_and_si128, core.core_arch.x86.sse2._mm_xor_si128,
    u128_to_m128i_eq, poly_carry_mask_bv, bind_ok, add_self_eq]
  congr 1
  have e1 : (I32.bv 211#i32).toNat = 211 := by decide
  have e2 : (I32.bv 31#i32).toNat = 31 := by decide
  simp only [e1, e2, ofLanes32, lane32, lane64, skBV]
  norm_num
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases hb : h.getLsbD 127 <;>
    interval_cases i <;>
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_sshiftRight, carry_mask_bit, BitVec.msb_eq_getLsbD_last,
      ] <;>
    simp (config := { decide := true }) [hb, ← BitVec.getLsbD_eq_getElem]


theorem lane64_0 (x : BitVec 128) : lane64 x 0 = lo x := rfl
theorem lane64_1 (x : BitVec 128) : lane64 x 1 = hi x := rfl

theorem xor_zero' {n : Nat} (x : BitVec n) : x ^^^ (0 : BitVec n) = x := BitVec.xor_zero

theorem poly_hi_lo : lo 0xc2000000_00000000#128 = c64 := by decide

/-- SymCrypt folds over Fin 64, Rind recurses on the number of partial products. -/
theorem symcrypt_clmul (a b : BitVec 64) : Spec.AESGCM.clmul64 a b = clmul a b := by
  have fold (n : Nat) : Fin.foldl n (fun (acc : BitVec 128) i =>
      if b.getLsbD i.val then acc ^^^ (a.zeroExtend 128 <<< i.val) else acc) 0 = clmulAux a b n := by
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [Fin.foldl_succ_last, clmulAux]
      simp only [Fin.val_castSucc, Fin.val_last, ih]
      by_cases h : b.getLsbD k <;> simp [h]
  rw [clmul]
  exact fold 64

/-- The packed result of SymCrypt's clmulepi64_si128.spec. Bits 0 and 4
also select the subwords in s2n-bignum's x86_PCLMULQDQ. -/
theorem pclmul_eq (imm : Std.I32) (a b : BitVec 128) :
    core.core_arch.x86.pclmulqdq._mm_clmulepi64_si128 imm a b =
      ok (Spec.AESGCM.clmul64 (if imm.bv.getLsbD 0 then hi a else lo a)
        (if imm.bv.getLsbD 4 then hi b else lo b)) := by
  rw [symcrypt_clmul, core.core_arch.x86.pclmulqdq._mm_clmulepi64_si128]
  split <;> split <;> rfl

theorem mul_eq (a b : BitVec 128) : low.x86_64.ghash._mul a b = ok (mulModel a b) := by
  have e0 : (I32.bv 0#i32).getLsbD 0 = false := by decide
  have e4 : (I32.bv 0#i32).getLsbD 4 = false := by decide
  have f0 : (I32.bv 17#i32).getLsbD 0 = true := by decide
  have f4 : (I32.bv 17#i32).getLsbD 4 = true := by decide
  simp only [low.x86_64.ghash._mul, low.x86_64.ghash.zero, low.x86_64.ghash.xor_halves,
    u128_to_m128i_eq, poly_hi_bv, core.core_arch.x86.sse2._mm_setzero_si128,
    core.core_arch.x86.sse2._mm_shuffle_epi32, core.core_arch.x86.sse2._mm_xor_si128,
    pclmul_eq, symcrypt_clmul, swap_lanes, bind_ok, e0, e4, f0, f4,
    Bool.false_eq_true, ite_false, ite_true, xor_zero', poly_hi_lo]
  rfl

/-! ## The GHASH key powers, `ClmulTable` and `AvxKernel::new` -/

/-- The key `h`'s powers, H^8 down to H, as `ClmulTable::powers` returns them. -/
def clmulPowers (h : BitVec 128) : low.x86_64.ghash.Clmul :=
  Std.Array.make 8#usize ((ghashPowers h).reverse.map storeBytes) (by simp [ghashPowers])

theorem load_eq (b : Std.Array Std.U8 16#usize) : low.x86_64.aes.load b = ok (loadBytes b.val) := by
  simp only [low.x86_64.aes.load, lift, core.num.U128.from_le_bytes, bind_ok, u128_to_m128i_eq, loadBytes,
    leBytesToQuad32]
  congr 1
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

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

private theorem store_power (v : BitVec 128) :
    low.x86_64.ghash.ClmulTable.powers.closure.Insts.CoreOpsFunctionFnMutTuple__m128iArrayU816.call_mut
      () v = ok (storeBytes v, ()) := by
  have h := congrArg (fun r => Aeneas.Std.bind r (fun a => ok (a, ()))) (store_eq v)
  simpa only [low.x86_64.aes.store, Std.bind_assoc, lift, bind_ok,
    low.x86_64.ghash.ClmulTable.powers.closure.Insts.CoreOpsFunctionFnMutTuple__m128iArrayU816.call_mut] using h

theorem powers_eq (h : Std.U128) : low.x86_64.ghash.ClmulTable.impl.powers h = ok (clmulPowers h.bv) := by
  simp only [low.x86_64.ghash.ClmulTable.impl.powers, u128_to_m128i_eq, big_endian_eq,
    mul_eq, bind_ok, clmulPowers, ghashPowers, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append]
  simp [core.array.Array.map, store_power]
  rfl

theorem clmul_new_eq (h : Std.U128) (hw : low.x86_64.cpu.HaveAesHardware) :
    low.x86_64.ghash.ClmulTable.new h hw = ok { powers := clmulPowers h.bv } := by
  simp only [low.x86_64.ghash.ClmulTable.new, powers_eq, bind_ok]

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
