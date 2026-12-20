module
public import Rind.Aarch64.Aes.Funs
public import Rind.GhashSpec
public import Rind.GcmSpec
public import Rind.RowSelect
public import ArmPilot.Generated.Execute
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd Polynomial
open core.core_arch.arm_shared.neon.generated core.core_arch.aarch64.neon.generated

/-!
# rind's PMULL GHASH

`Ghash::add`, which Aeneas translates, hashes blocks as Vale's
`ghash_LE` does, for the table `PmullTable::new` builds: its `mul!` is the
x86 one's Karatsuba step with the key's halves stored swapped, so the
argument of `Rind.X86_64.GhashClmul` carries over, each step's terms
`Rind.Gf128`'s `karaTerms` and its `reduce!` `reduceModel`.
-/

local notation "P" => Polynomial (ZMod 2)
local notation "V" => core.core_arch.arm_shared.neon.uint64x2_t

set_option maxRecDepth 20000

namespace rind.aarch64.pmull
open rind.aarch64.aes

/-! ## The PMULL steps -/

theorem lane64_0 (x : BitVec 128) : lane64 x 0 = lo x := rfl
theorem lane64_1 (x : BitVec 128) : lane64 x 1 = hi x := rfl

theorem xor_zero' {n : Nat} (x : BitVec n) : x ^^^ (0 : BitVec n) = x := BitVec.xor_zero

/-- `vextq_u64::<1>(x, x)` swaps the halves. -/
theorem ext1_eq (x : V) : vextq_u64 1#i32 x x = ok (swap x) := by
  have : (I32.bv 1#i32).toNat = 1 := by decide
  simp only [vextq_u64, this]
  congr 1
  apply BitVec.eq_of_getLsbD_eq; intro i hk
  simp only [swap, lo, rind.vale.hi, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', Nat.one_mod, mul_one, hk, decide_true, Bool.true_and]
  by_cases h : i < 64
  · simp [h, Nat.add_comm]
  · simp [h, show ¬ 64 + i < 128 by omega, show i - 64 < 64 by omega, show 64 + i - 128 = i - 64 by omega]

/-- The Sail importer replaces ASL's loop by this fold. It scans the first
operand, whereas the shared GHASH product scans the second. -/
theorem polynomialMult_eq (x y : BitVec 64) : ArmPilot.PolynomialMult x y = clmul x y := by
  have fold (n : Nat) :
      (List.range n).foldl (fun (acc : BitVec 128) i =>
        if x.getLsbD i then acc ^^^ (y.setWidth 128 <<< i) else acc) 0 = clmulAux y x n := by
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil, clmulAux]
      by_cases h : x.getLsbD k <;> simp [h]
  calc
    _ = clmul y x := by rw [clmul]; exact fold 64
    _ = clmul x y := toPoly_inj (by rw [toPoly_clmul, toPoly_clmul, mul_comm])

/-- Agreement with the imported arithmetic, independent of register decoding. -/
theorem vmull_sail (x y : Std.U64) :
    vmull_p64 x y = ok ⟨ArmPilot.PolynomialMult x.bv y.bv⟩ := by
  rw [polynomialMult_eq, vmull_p64]

theorem p64_eq (a b : V) : low.aarch64.ghash.vmull_p64_fix a b = ok (clmul (lo a) (lo b)) := by
  simp [low.aarch64.ghash.vmull_p64_fix, vgetq_lane_u64, vmull_sail, polynomialMult_eq, lane64_0]

theorem high_p64_eq (a b : V) : low.aarch64.ghash.vmull_high_p64_fix a b = ok (clmul (hi a) (hi b)) := by
  simp [low.aarch64.ghash.vmull_high_p64_fix, vgetq_lane_u64, vmull_sail, polynomialMult_eq, lane64_1]

theorem lo_swap (x : BitVec 128) : lo (swap x) = hi x := by simp [swap, lo_append]
theorem hi_swap (x : BitVec 128) : hi (swap x) = lo x := by simp [swap, hi_append]

theorem hi_swap_xor (x : BitVec 128) : hi (swap x ^^^ x) = lo (swap x ^^^ x) := by
  rw [hi_xor, lo_xor, hi_swap, lo_swap, BitVec.xor_comm]

/-- `mul!` adds the Karatsuba terms of `x` times `h`, given `h` swapped and
the lane `mul_m` reads holding `h`'s halves XORed. -/
theorem mulStep_eq (lo' mi hi' x h m : V) (high : Bool)
    (hm : lane64 m (if high then 1 else 0) = lo (swap h ^^^ h)) :
    low.aarch64.ghash.mulStep lo' mi hi' x (swap h) m high =
      ok ((karaTerms x h).1 ^^^ lo', (karaTerms x h).2.1 ^^^ mi, (karaTerms x h).2.2 ^^^ hi') := by
  cases high
  · simp only [Bool.false_eq_true, ite_false, lane64_0] at hm
    simp only [low.aarch64.ghash.mulStep, ext1_eq, high_p64_eq, p64_eq, veorq_u64, bind_ok,
      Bool.false_eq_true, ite_false, hi_swap, lo_swap, karaTerms, hm]
  · simp only [ite_true, lane64_1] at hm
    simp only [low.aarch64.ghash.mulStep, ext1_eq, high_p64_eq, p64_eq, veorq_u64, bind_ok,
      ite_true, hi_swap_xor, hi_swap, lo_swap, karaTerms, hm]

theorem poly_hi_lo : lo 0xc2000000_00000000_c2000000_00000000#128 = c64 := by decide

theorem reduce_eq (lo' mi hi' : V) : low.aarch64.ghash.reduce lo' mi hi' = ok (reduceModel lo' mi hi') := by
  simp only [low.aarch64.ghash.reduce, low.aarch64.ghash.GF128_POLY_HI, ext1_eq, p64_eq, veorq_u64,
    bind_ok, poly_hi_lo, reduceModel]

theorem zero_eq : low.aarch64.ghash.zero = ok 0 := rfl

theorem mul_eq (a b : V) : low.aarch64.ghash._mul a b = ok (mulModel a b) := by
  simp only [low.aarch64.ghash._mul, low.aarch64.ghash.zero, low.aarch64.ghash.xor_halves,
    low.aarch64.ghash.GF128_POLY_HI, ext1_eq, p64_eq, high_p64_eq, veorq_u64, bind_ok, poly_hi_lo,
    xor_zero', hi_swap, lo_swap, mulModel]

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

/-- `SSHR` by 31: the sign bit in every bit. -/
theorem sshr31 (x : BitVec 32) : x.sshiftRight 31 = if x.getLsbD 31 then 0xffffffff#32 else 0#32 := by
  by_cases hb : x.getLsbD 31 <;> simp only [hb, ite_true, Bool.false_eq_true, ite_false] <;>
    apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;> interval_cases i <;>
    simp only [BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last] <;>
    simp (config := { decide := true }) [hb, -BitVec.getLsbD_eq_getElem]

/-- The two lanes doubled, as one shift of the whole: lane 0's top bit carries
into lane 1's bottom. -/
theorem shift_halves (h : BitVec 128) :
    (h.extractLsb' 64 64 <<< 1 ++ h.extractLsb' 0 64 <<< 1) =
      (h <<< 1) ^^^ (if h.getLsbD 63 then 0x10000000000000000#128 else 0#128) := by
  by_cases hb : h.getLsbD 63 <;> simp only [hb, ite_true, Bool.false_eq_true, ite_false] <;>
    apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;> interval_cases i <;>
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_append, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_extractLsb'] <;>
    simp (config := { decide := true }) [hb, -BitVec.getLsbD_eq_getElem]

theorem lane32_app0 (a b c d : BitVec 32) : lane32 (a ++ b ++ c ++ d) 0 = d :=
  rind.select.lane32_ofLanes32 (fun i => if i = 0 then d else if i = 1 then c else if i = 2 then b else a)
    (by decide : 0 < 4)
theorem lane32_app1 (a b c d : BitVec 32) : lane32 (a ++ b ++ c ++ d) 1 = c :=
  rind.select.lane32_ofLanes32 (fun i => if i = 0 then d else if i = 1 then c else if i = 2 then b else a)
    (by decide : 1 < 4)
theorem lane32_app2 (a b c d : BitVec 32) : lane32 (a ++ b ++ c ++ d) 2 = b :=
  rind.select.lane32_ofLanes32 (fun i => if i = 0 then d else if i = 1 then c else if i = 2 then b else a)
    (by decide : 2 < 4)
theorem lane32_app3 (a b c d : BitVec 32) : lane32 (a ++ b ++ c ++ d) 3 = a :=
  rind.select.lane32_ofLanes32 (fun i => if i = 0 then d else if i = 1 then c else if i = 2 then b else a)
    (by decide : 3 < 4)

theorem big_endian_eq (h : V) : low.aarch64.ghash.gf128_big_endian h = ok (skBV h) := by
  have e0 : (I32.bv 0#i32).toNat = 0 := by decide
  have e1 : (I32.bv 1#i32).toNat = 1 := by decide
  have e2 : (I32.bv 2#i32).toNat = 2 := by decide
  have e3 : (I32.bv 3#i32).toNat = 3 := by decide
  have e31 : (I32.bv 31#i32).toNat = 31 := by decide
  simp only [low.aarch64.ghash.gf128_big_endian, low.aarch64.ghash.GF128_POLY_CARRY_MASK,
    vreinterpretq_s32_u64, vreinterpretq_u64_s32, vgetq_lane_s32, vsetq_lane_s32, vshrq_n_s32,
    vaddq_u64, vandq_u64, veorq_u64, bind_ok, e0, e1, e2, e3, e31]
  congr 1
  simp only [ofLanes32, lane32_app0, lane32_app1, lane32_app2, lane32_app3, Nat.reduceMod,
    Nat.reduceEqDiff, ite_true, ite_false]
  have bv : ∀ x : BitVec 32, I32.bv (x#iscalar) = x := fun _ => rfl
  have l1 : lane64 h 1 = h.extractLsb' 64 64 := rfl
  have l0 : lane64 h 0 = h.extractLsb' 0 64 := rfl
  have b3 : (lane32 h 3).getLsbD 31 = h.getLsbD 127 := by simp [lane32]
  have b1 : (lane32 h 1).getLsbD 31 = h.getLsbD 63 := by simp [lane32]
  have b0 : (lane32 h 0).getLsbD 31 = h.getLsbD 31 := by simp [lane32]
  simp only [bv, min_self, sshr31, b3, b1, b0, l1, l0, add_self_eq, shift_halves, skBV]
  cases h.getLsbD 127 <;> cases h.getLsbD 63 <;> cases h.getLsbD 31 <;>
    simp only [ite_true, ite_false, Bool.false_eq_true] <;>
    rw [BitVec.xor_assoc] <;> congr 1

/-! ## The table `PmullTable::new` builds -/

/-- `vzip1q_u64(xor_halves(a), xor_halves(b))`: `a`'s halves XORed in the low
lane, `b`'s in the high. -/
def zipm (a b : BitVec 128) : BitVec 128 := lo (swap b ^^^ b) ++ lo (swap a ^^^ a)

/-- `htable` for the key powers `p`, H to H^8: each pair of powers swapped,
their halves XORed zipped between them. -/
def htableOf (p : List (BitVec 128)) : List (Std.Array U64 2#usize) :=
  [swap p[0]!, zipm p[0]! p[1]!, swap p[1]!, swap p[2]!, zipm p[2]! p[3]!, swap p[3]!,
    swap p[4]!, zipm p[4]! p[5]!, swap p[5]!, swap p[6]!, zipm p[6]! p[7]!, swap p[7]!].map wordsOf

/-- A table for the GHASH key `H`: `htableOf` H to H^8, each shifted as
Vale's `shift_key_1` does. -/
def TableFor (H : P) (t : low.aarch64.ghash.PmullTable) : Prop :=
  ∃ p : List (BitVec 128), (∀ i < 8, toPoly p[i]! = shiftKey1 128 gf128ModulusLowTerms (gPower H (i + 1))) ∧
    t.htable.val = htableOf p

theorem xor_halves_eq (h : V) : low.aarch64.ghash.xor_halves h = ok (swap h ^^^ h) := by
  simp [low.aarch64.ghash.xor_halves, ext1_eq, veorq_u64]

/-- The table stores the low 64-bit word first. -/
theorem to_words_eq (x : BitVec 128) :
    low.aarch64.ghash.to_words x = ok (wordsOf x) := by
  have hlo : x.setWidth 64 = x.extractLsb' 0 64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
  have h0 : UScalar.cast .U64 (UScalar.mk x : U128) = (⟨lo x⟩ : U64) := by
    apply U64.bv_eq_imp_eq
    simp [UScalar.cast_bv_eq, lo, hlo]
  have hshift : x.ushiftRight 64 = (hi x).setWidth 128 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi'
    by_cases h : i < 64
    · simp [hi, h, hi']
    · simp [hi, h, hi', BitVec.getLsbD_of_ge x (64 + i) (by omega)]
  have hcast : UScalar.cast .U64 (⟨(hi x).setWidth 128⟩ : U128) = (⟨hi x⟩ : U64) := by
    apply U64.bv_eq_imp_eq
    simp [UScalar.cast_bv_eq]
  simp only [low.aarch64.ghash.to_words, low.aarch64.ghash.to_u128, wordsOf, h0,
    HShiftRight.hShiftRight, UScalar.shiftRight_IScalar, show (64#i32).val ≥ 0 by decide,
    show (64#i32).toNat = 64 by decide, UScalar.shiftRight,
    show 64 < UScalarTy.U128.numBits by decide, ↓reduceIte, lift, hshift, hcast, bind_ok]

theorem from_words_eq (x : BitVec 128) :
    low.aarch64.ghash.from_words (wordsOf x) = ok x := by
  have h0 : (wordsOf x).index_usize 0#usize = ok (⟨lo x⟩ : U64) := by
    simp [wordsOf, Std.Array.index_usize]
  have h1 : (wordsOf x).index_usize 1#usize = ok (⟨hi x⟩ : U64) := by
    simp [wordsOf, Std.Array.index_usize]
  simp only [low.aarch64.ghash.from_words, low.aarch64.ghash.from_u128, h0, h1,
    HShiftLeft.hShiftLeft, UScalar.shiftLeft_IScalar, show (64#i32).val ≥ 0 by decide,
    ite_true, show (64#i32).toNat = 64 by decide, UScalar.shiftLeft,
    show 64 < UScalarTy.U128.numBits by decide,
    bind_ok, lift, UScalar.cast_bv_eq, UScalar.bv_or]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hk
  have hi128 : i < 128 := by simpa [UScalarTy.U128_numBits_eq] using hk
  by_cases h : i < 64
  · simp [lo, h, hi128]
  · have h' : i - 64 < 64 := by omega
    have heq : 64 + (i - 64) = i := by omega
    simp [hi, lo, h, hi128, h', heq, BitVec.getLsbD_extractLsb']

/-- The table `PmullTable::new` builds for the key `h`. -/
def pmullTableOf (h : BitVec 128) (o : Option low.aarch64.cpu.HaveSha3)
    (vg : low.aarch64.aes_gcm_vg.LazyVgKey) : low.aarch64.ghash.PmullTable where
  htable := Std.Array.make 12#usize (htableOf (ghashPowers h)) (by simp [htableOf])
  eight_way := o
  vg := vg

theorem closure_eq (a b : V) :
    low.aarch64.ghash.htable.closure.Insts.CoreOpsFunctionFnPairuint64x2_tuint64x2_tuint64x2_t.call
      () (a, b) = ok (zipm a b) := by
  simp [low.aarch64.ghash.htable.closure.Insts.CoreOpsFunctionFnPairuint64x2_tuint64x2_tuint64x2_t.call,
    xor_halves_eq, vzip1q_u64, zipm, lane64_0]

theorem pmull_new_spec (h : Std.U128) (tok : low.aarch64.cpu.HaveCryptoExt)
    (o : Option low.aarch64.cpu.HaveSha3) (ho : low.aarch64.cpu.HaveSha3.check = ok o) :
    ∃ t, low.aarch64.ghash.PmullTable.new h tok = ok t ∧ TableFor (toPoly h.bv) t ∧ t.eight_way = o ∧
      t.vg = ⟨none, tok⟩ := by
  refine ⟨pmullTableOf h.bv o ⟨none, tok⟩, ?_, ⟨ghashPowers h.bv, ghashPowers_spec h.bv, rfl⟩, rfl, rfl⟩
  simp only [low.aarch64.ghash.PmullTable.new, low.aarch64.ghash.from_u128, low.aarch64.ghash.htable,
    big_endian_eq, mul_eq, ext1_eq, closure_eq, bind_ok, ho, low.aarch64.aes_gcm_vg.LazyVgKey.new, to_words_eq]
  simp [Std.Array.make, Std.Array.index_usize]
  congr

/-! ## `mul!` against the table -/

theorem mulStep_lo (lo' mi hi' x a b : V) :
    low.aarch64.ghash.mulStep lo' mi hi' x (swap a) (zipm a b) false =
      ok ((karaTerms x a).1 ^^^ lo', (karaTerms x a).2.1 ^^^ mi, (karaTerms x a).2.2 ^^^ hi') :=
  mulStep_eq _ _ _ _ _ _ _ (by simp [zipm, lane64_0, lo_append])

theorem mulStep_hi (lo' mi hi' x a b : V) :
    low.aarch64.ghash.mulStep lo' mi hi' x (swap b) (zipm a b) true =
      ok ((karaTerms x b).1 ^^^ lo', (karaTerms x b).2.1 ^^^ mi, (karaTerms x b).2.2 ^^^ hi') :=
  mulStep_eq _ _ _ _ _ _ _ (by simp [zipm, lane64_1, hi_append])

/-- The powers H^n down to H. -/
def powersDesc (p : List (BitVec 128)) (n : Nat) : List (BitVec 128) :=
  (List.range n).reverse.map fun i => p[i]!

theorem powersDesc_succ (p : List (BitVec 128)) (n : Nat) :
    powersDesc p (n + 1) = p[n]! :: powersDesc p n := by
  simp [powersDesc, List.range_succ]

theorem sum_powersDesc (H : P) (hH : Small H) (p : List (BitVec 128))
    (hp : ∀ i < 8, toPoly p[i]! = shiftKey1 128 gf128ModulusLowTerms (gPower H (i + 1))) :
    ∀ xs : List (BitVec 128), xs.length ≤ 8 →
      ((xs.zip (powersDesc p xs.length)).map fun q => toPoly (mulModel q.1 q.2)).sum =
        sumPow H (xs.map toPoly)
  | [], _ => by simp [powersDesc, sumPow_nil]
  | x :: xs, hl => by
    rw [List.length_cons, powersDesc_succ, List.zip_cons_cons, List.map_cons, List.sum_cons,
      sum_powersDesc H hH p hp xs (by simp at hl; omega), List.map_cons, sumPow_cons, List.length_map,
      mul_data _ _ _ (small_gPower H hH _) (hp xs.length (by simp at hl; omega))]

theorem toPoly_reduceAll_powers (H : P) (hH : Small H) (p : List (BitVec 128))
    (hp : ∀ i < 8, toPoly p[i]! = shiftKey1 128 gf128ModulusLowTerms (gPower H (i + 1)))
    (xs : List (BitVec 128)) (hl : xs.length ≤ 8) :
    toPoly (reduceAll (xs.zip (powersDesc p xs.length))) = sumPow H (xs.map toPoly) := by
  rw [toPoly_reduceAll, sum_powersDesc H hH p hp xs hl]

theorem idx {α : Type} [Inhabited α] (a : Std.Array α 12#usize) (i : Usize) (hi : i.val < 12) :
    a.index_usize i = ok a.val[i.val]! := by
  have h := Array.index_usize_spec a i (by simpa using hi)
  rw [getElem!_pos a.val i.val (by simpa using hi)]
  revert h; cases a.index_usize i <;> simp_all

theorem mul8_eq (t : low.aarch64.ghash.PmullTable) (p : List (BitVec 128)) (ht : t.htable.val = htableOf p)
    (x1 x2 x3 x4 x5 x6 x7 x8 : BitVec 128) :
    low.aarch64.ghash._mul8 t x1 x2 x3 x4 x5 x6 x7 x8 =
      ok (reduceAll ([x1, x2, x3, x4, x5, x6, x7, x8].zip (powersDesc p 8))) := by
  simp only [low.aarch64.ghash._mul8]
  simp (disch := decide) only [idx, ht, htableOf, List.getElem!_cons_succ,
    List.getElem!_cons_zero, from_words_eq,
    zero_eq, ext1_eq, p64_eq, high_p64_eq, veorq_u64, low.aarch64.ghash.GF128_POLY_HI,
    bind_ok, UScalar.ofNatCore_val_eq, reduceAll, accum, powersDesc, List.range_succ, List.range_zero, List.nil_append,
    List.reverse_cons, List.reverse_nil, List.map_cons, List.map_nil, List.cons_append,
    List.zip_cons_cons, List.zip_nil_right, karaTerms, reduceModel]
  simp only [hi_swap, lo_swap, hi_swap_xor, zipm, hi_append, lo_append, poly_hi_lo]

theorem mul_h_eq (t : low.aarch64.ghash.PmullTable) (p : List (BitVec 128)) (ht : t.htable.val = htableOf p)
    (x : BitVec 128) :
    low.aarch64.ghash._mul_h t x = ok (reduceAll ([x].zip (powersDesc p 1))) := by
  simp only [low.aarch64.ghash._mul_h]
  simp (disch := decide) only [idx, ht, htableOf, List.getElem!_cons_succ,
    List.getElem!_cons_zero, from_words_eq,
    zero_eq, ext1_eq, p64_eq, high_p64_eq, veorq_u64, low.aarch64.ghash.GF128_POLY_HI,
    bind_ok, UScalar.ofNatCore_val_eq, reduceAll,
    accum, powersDesc, List.range_one, List.reverse_singleton, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_left, karaTerms, reduceModel]
  simp only [hi_swap, lo_swap, zipm, lo_append, poly_hi_lo]

theorem toPoly_mul_h (H : P) (hH : Small H) (p : List (BitVec 128))
    (hp : ∀ i < 8, toPoly p[i]! = shiftKey1 128 gf128ModulusLowTerms (gPower H (i + 1))) (x : BitVec 128) :
    toPoly (reduceAll ([x].zip (powersDesc p 1))) = gf128MulRev (toPoly x) H := by
  have h1 := toPoly_reduceAll_powers H hH p hp [x] (by simp)
  rw [List.length_singleton] at h1
  rw [h1, List.map_cons, List.map_nil, sumPow_cons, sumPow_nil, List.length_nil, gPower_one, add_zero]

/-! ## `Ghash::add` -/

/-- `one_block` is one step of GHASH, and keeps the table. -/
theorem one_block_spec (H : P) (hH : Small H) (t : low.aarch64.ghash.PmullTable) (ht : TableFor H t)
    (g : low.aarch64.ghash.GhashTable) (c : V) (b : Std.U128) :
    ∃ y, low.aarch64.ghash.Ghash.one_block ⟨g, c⟩ t b = ok ⟨g, y⟩ ∧
      toPoly y = ghashPoly H (toPoly c) [toPoly b.bv] := by
  obtain ⟨p, hp, hv⟩ := ht
  refine ⟨reduceAll ([c ^^^ b.bv].zip (powersDesc p 1)), by
    simp only [low.aarch64.ghash.Ghash.one_block, low.aarch64.ghash.from_u128, veorq_u64, bind_ok,
      mul_h_eq t p hv], ?_⟩
  rw [toPoly_mul_h H hH p hp, ghashPoly_cons, ghashPoly_nil, toPoly_xor]

/-- `eight_blocks` hashes its eight blocks, and keeps the table. -/
theorem eight_blocks_spec (H : P) (hH : Small H) (t : low.aarch64.ghash.PmullTable) (ht : TableFor H t)
    (g : low.aarch64.ghash.GhashTable) (c : V) (b1 b2 b3 b4 b5 b6 b7 b8 : Std.U128) :
    ∃ y, low.aarch64.ghash.Ghash.eight_blocks ⟨g, c⟩ t b1 b2 b3 b4 b5 b6 b7 b8 = ok ⟨g, y⟩ ∧
      toPoly y = ghashPoly H (toPoly c)
        ([b1.bv, b2.bv, b3.bv, b4.bv, b5.bv, b6.bv, b7.bv, b8.bv].map toPoly) := by
  obtain ⟨p, hp, hv⟩ := ht
  refine ⟨reduceAll ((tailInputs c [b1.bv, b2.bv, b3.bv, b4.bv, b5.bv, b6.bv, b7.bv, b8.bv]).zip
    (powersDesc p 8)), by
    simp only [low.aarch64.ghash.Ghash.eight_blocks, low.aarch64.ghash.from_u128, veorq_u64, bind_ok,
      low.aarch64.ghash.mul8, mul8_eq t p hv]; rfl, ?_⟩
  have h := toPoly_reduceAll_powers H hH p hp (tailInputs c [b1.bv, b2.bv, b3.bv, b4.bv, b5.bv, b6.bv, b7.bv, b8.bv])
    (by simp [length_tailInputs])
  simp only [length_tailInputs, List.length_cons, List.length_nil] at h
  rw [h, sumPow_tailInputs H c _ (by simp)]

theorem exists_of_spec {α : Type} {x : Result α} {p : α → Prop} (h : x ⦃ p ⦄) : ∃ y, x = ok y ∧ p y := by
  cases x with
  | ret y => exact ⟨y, rfl, (WP.spec_ok y).1 h⟩
  | vis e k => exact absurd h (by simp [WP.spec_vis])
  | div => exact absurd h (by simp [WP.spec_div])

/-- `be_block` reads its slice's first 16 bytes as `u128::from_be_bytes`. -/
theorem be_block_spec (s : Slice U8) (h : 16 ≤ s.length) :
    low.aarch64.ghash.be_block s ⦃ u => u.bv = blockBE (s.val.take 16) ⦄ := by
  unfold low.aarch64.ghash.be_block
  step*
  have hl : s1.val.length = 16 := s1_post1
  rw [from_be_blockBE, to_slice_mut_back_post, s2_post, Std.Array.from_slice_val _ s1 (by simpa using hl), s1_post]
  simp [List.slice]

/-- A 128-byte chunk's whole blocks are its eight 16-byte slices. -/
theorem chunksOf_16_128 (c : List U8) (hc : c.length = 128) :
    chunksOf 16 c = [(c.drop 0).take 16, (c.drop 16).take 16, (c.drop 32).take 16, (c.drop 48).take 16,
      (c.drop 64).take 16, (c.drop 80).take 16, (c.drop 96).take 16, (c.drop 112).take 16] := by
  rw [chunksOf, hc]
  rfl

/-- What the eight-block loop leaves: the bytes past its whole 128-byte
chunks, and the hash of those chunks' blocks from `x`. -/
theorem add_pmull_loop0_spec (H : P) (hH : Small H) (t : low.aarch64.ghash.PmullTable) (ht : TableFor H t)
    (g : low.aarch64.ghash.GhashTable) (x : V) (bytes : Slice U8) :
    low.aarch64.ghash.Ghash.add_pmull_loop0 g x t bytes ⦃ r =>
      r.1 = g ∧ r.2.2.val = chunksRest 128 bytes.val ∧
      toPoly r.2.1 = ghashPoly H (toPoly x) (((chunksOf 128 bytes.val).flatMap padBlocks).map toPoly) ⦄ := by
  unfold low.aarch64.ghash.Ghash.add_pmull_loop0
  apply loop.spec_decr_nat (fun s => s.2.2.length)
    (fun s => s.1 = g ∧ ∃ pre : List U8, bytes.val = pre ++ s.2.2.val ∧ pre.length % 128 = 0 ∧
      toPoly s.2.1 = ghashPoly H (toPoly x) (((chunksOf 128 pre).flatMap padBlocks).map toPoly))
  · rintro ⟨g', u, r⟩ ⟨hg, pre, hb, hpre, hu⟩
    simp only at hg hb hu ⊢
    subst hg
    unfold low.aarch64.ghash.Ghash.add_pmull_loop0.body
    dsimp only
    split
    · rename_i hge
      have hr : 128 ≤ r.length := by simpa using hge
      step with core.slice.Slice.split_at.spec as ⟨c, tl, hcl, htl, hcv, htv⟩
      have hcl' : c.val.length = 128 := hcl
      step with be_block_spec as ⟨b1, hb1⟩
      step as ⟨s1, hs1, hs1l⟩
      step with be_block_spec as ⟨b2, hb2⟩
      step as ⟨s2, hs2, hs2l⟩
      step with be_block_spec as ⟨b3, hb3⟩
      step as ⟨s3, hs3, hs3l⟩
      step with be_block_spec as ⟨b4, hb4⟩
      step as ⟨s4, hs4, hs4l⟩
      step with be_block_spec as ⟨b5, hb5⟩
      step as ⟨s5, hs5, hs5l⟩
      step with be_block_spec as ⟨b6, hb6⟩
      step as ⟨s6, hs6, hs6l⟩
      step with be_block_spec as ⟨b7, hb7⟩
      step as ⟨s7, hs7, hs7l⟩
      step with be_block_spec as ⟨b8, hb8⟩
      obtain ⟨y, hy, hyp⟩ := eight_blocks_spec H hH t ht g' u b1 b2 b3 b4 b5 b6 b7 b8
      rw [hy]
      simp only [bind_ok, WP.spec_ok]
      refine ⟨trivial, ⟨pre ++ c.val, by rw [hb, htv, hcv, List.append_assoc, List.take_append_drop], ?_, ?_⟩, ?_⟩
      · rw [List.length_append, hcl']; omega
      · have hc : chunksOf 128 (pre ++ c.val) = chunksOf 128 pre ++ [c.val] := by
          rw [chunksOf_append (by decide) (pre.length / 128) _ _ (by omega), chunksOf_self _ (by decide) hcl']
        rw [hyp, hu, hc, List.flatMap_append, List.map_append, ghashPoly_append, List.flatMap_singleton,
          padBlocks_128 _ hcl', chunksOf_16_128 _ hcl', hb1, hb2, hs1, hb3, hs2, hb4, hs3, hb5, hs4, hb6, hs5,
          hb7, hs6, hb8, hs7]
        simp only [List.map_cons, List.map_nil, List.drop_zero]
      · simp only [Slice.length] at htl hr ⊢; omega
    · rename_i hlt
      have hr : r.length < 128 := by simpa using hlt
      simp only [WP.spec_ok]
      have hj : pre.length = 128 * (pre.length / 128) := by omega
      refine ⟨trivial, ?_, ?_⟩
      · rw [hb, chunksRest_append (by decide) _ _ _ hj, chunksRest_of_lt hr]
      · rw [hu, hb, chunksOf_append (by decide) _ _ _ hj, chunksOf_of_lt hr, List.append_nil]
  · exact ⟨rfl, [], by simp, by simp, by simp [chunksOf, ghashPoly_nil]⟩

/-- What the one-block loop leaves: the bytes past its whole blocks, and the
hash of those blocks from `x`. -/
theorem add_pmull_loop1_spec (H : P) (hH : Small H) (t : low.aarch64.ghash.PmullTable) (ht : TableFor H t)
    (g : low.aarch64.ghash.GhashTable) (x : V) (bytes : Slice U8) :
    low.aarch64.ghash.Ghash.add_pmull_loop1 g x t bytes ⦃ r =>
      r.1 = g ∧ r.2.2.val = chunksRest 16 bytes.val ∧
      toPoly r.2.1 = ghashPoly H (toPoly x) (((chunksOf 16 bytes.val).map blockBE).map toPoly) ⦄ := by
  unfold low.aarch64.ghash.Ghash.add_pmull_loop1
  apply loop.spec_decr_nat (fun s => s.2.2.length)
    (fun s => s.1 = g ∧ ∃ pre : List U8, bytes.val = pre ++ s.2.2.val ∧ pre.length % 16 = 0 ∧
      toPoly s.2.1 = ghashPoly H (toPoly x) (((chunksOf 16 pre).map blockBE).map toPoly))
  · rintro ⟨g', u, r⟩ ⟨hg, pre, hb, hpre, hu⟩
    simp only at hg hb hu ⊢
    subst hg
    unfold low.aarch64.ghash.Ghash.add_pmull_loop1.body
    dsimp only
    split
    · rename_i hge
      have hr : 16 ≤ r.length := by simpa using hge
      step with core.slice.Slice.split_at.spec as ⟨c, tl, hcl, htl, hcv, htv⟩
      step with be_block_spec as ⟨blk, hblk⟩
      obtain ⟨y, hy, hyp⟩ := one_block_spec H hH t ht g' u blk
      rw [hy]
      simp only [bind_ok, WP.spec_ok]
      have hcl' : c.val.length = 16 := hcl
      refine ⟨trivial, ⟨pre ++ c.val, by rw [hb, htv, hcv, List.append_assoc, List.take_append_drop], ?_, ?_⟩, ?_⟩
      · rw [List.length_append, hcl']; omega
      · have hc : chunksOf 16 (pre ++ c.val) = chunksOf 16 pre ++ [c.val] := by
          rw [chunksOf_append (by decide) (pre.length / 16) _ _ (by omega), chunksOf_self _ (by decide) hcl']
        have hb' : blk.bv = blockBE c.val := by rw [hblk, List.take_of_length_le (by omega)]
        rw [hyp, hu, hc, List.map_append, List.map_append, ghashPoly_append, hb']
        simp only [List.map_cons, List.map_nil]
      · simp only [Slice.length] at htl hr ⊢; omega
    · rename_i hlt
      have hr : r.length < 16 := by simpa using hlt
      simp only [WP.spec_ok]
      have hj : pre.length = 16 * (pre.length / 16) := by omega
      refine ⟨trivial, ?_, ?_⟩
      · rw [hb, chunksRest_append (by decide) _ _ _ hj, chunksRest_of_lt hr]
      · rw [hu, hb, chunksOf_append (by decide) _ _ _ hj, chunksOf_of_lt hr, List.append_nil]
  · exact ⟨rfl, [], by simp, by simp, by simp [chunksOf, ghashPoly_nil]⟩

/-- `Ghash::add` on a PMULL table hashes the padded blocks of the bytes from
the state `x`, for a table of `H`'s powers. -/
theorem add_pmull_spec (H : P) (hH : Small H) (t : low.aarch64.ghash.PmullTable) (ht : TableFor H t)
    (g : low.aarch64.ghash.GhashTable) (x : V) (bytes : Slice U8) :
    ∃ y, low.aarch64.ghash.Ghash.add_pmull ⟨g, x⟩ t bytes = ok ⟨g, y⟩ ∧
      toPoly y = ghashPoly H (toPoly x) ((padBlocks bytes.val).map toPoly) := by
  have hw : low.aarch64.ghash.Ghash.add_pmull ⟨g, x⟩ t bytes ⦃ r =>
      r.table = g ∧ toPoly r.current = ghashPoly H (toPoly x) ((padBlocks bytes.val).map toPoly) ⦄ := by
    unfold low.aarch64.ghash.Ghash.add_pmull
    step with add_pmull_loop0_spec H hH t ht as ⟨g0, u0, r0, hg0, hr0, hu0⟩
    step with add_pmull_loop1_spec H hH t ht as ⟨g1, u1, r1, hg1, hr1, hu1⟩
    have hsplit : padBlocks bytes.val = (chunksOf 128 bytes.val).flatMap padBlocks ++
        ((chunksOf 16 r0.val).map blockBE ++ if r1.val = [] then [] else [tailBlock r1.val]) := by
      rw [padBlocks_split, ← hr0, padBlocks, hr1]
    have hpoly : ∀ z : V, toPoly z = ghashPoly H (toPoly u1)
        ((if r1.val = [] then [] else [tailBlock r1.val]).map toPoly) →
        toPoly z = ghashPoly H (toPoly x) ((padBlocks bytes.val).map toPoly) := by
      intro z hz
      rw [hz, hu1, hu0, hsplit, List.map_append, List.map_append, ghashPoly_append, ghashPoly_append]
    have hrl : r1.length < 16 := by
      simp only [Slice.length, hr1, chunksRest_length]; omega
    step as ⟨b, hbe⟩
    split
    · rename_i hb1
      have he : r1.val = [] := by simpa [hb1, Slice.length] using hbe
      simp only [WP.spec_ok]
      exact ⟨by rw [hg1, hg0], hpoly u1 (by simp [he, ghashPoly_nil])⟩
    · rename_i hb1
      have he : r1.val ≠ [] := by intro h; apply hb1; simp [hbe, Slice.length, h]
      step with Array.index_mut_SliceIndexRangeToUsizeSlice (Std.Array.repeat 16#usize 0#u8)
        { «end» := r1.len } (by scalar_tac) as ⟨s, back, hs, hsl, hback⟩
      step with core.slice.Slice.copy_from_slice.step_spec _ s r1 (by rw [hsl]; simp) as ⟨s1, hs1⟩
      simp only [lift, bind_ok]
      obtain ⟨y, hy, hyp⟩ := one_block_spec H hH t ht g1 u1 (core.num.U128.from_be_bytes (back s1))
      rw [hy, WP.spec_ok]
      refine ⟨by rw [hg1, hg0], hpoly y ?_⟩
      have hlast : (back r1).val = r1.val ++ List.replicate (16 - r1.val.length) 0#u8 := by
        have hrep : (Std.Array.repeat 16#usize 0#u8).val = List.replicate 16 0#u8 := rfl
        simp only [Slice.length] at hrl
        rw [hback, hrep, List.setSlice!]
        simp only [List.take_zero, List.length_replicate, Nat.sub_zero, Nat.min_eq_left hrl.le,
          List.take_of_length_le le_rfl, Nat.zero_add, List.drop_replicate, List.nil_append]
      rw [hyp, from_be_blockBE, hs1, hlast, ite_eq_right he]
      simp only [List.map_cons, List.map_nil, tailBlock]
  obtain ⟨⟨g', y⟩, hy, hg, hyp⟩ := exists_of_spec hw
  simp only at hg hyp
  subst hg
  exact ⟨y, hy, hyp⟩

/-- `Ghash::add` on a PMULL table of `H`'s powers hashes the padded blocks of
the bytes from the state `x`. -/
theorem ghash_add_spec (H : P) (hH : Small H) (t : low.aarch64.ghash.PmullTable) (ht : TableFor H t)
    (x : V) (bytes : Slice U8) :
    ∃ y, low.aarch64.ghash.Ghash.add ⟨.Pmull t, x⟩ bytes = ok ⟨.Pmull t, y⟩ ∧
      toPoly y = ghashPoly H (toPoly x) ((padBlocks bytes.val).map toPoly) := by
  obtain ⟨y, hy, hyp⟩ := add_pmull_spec H hH t ht (.Pmull t) x bytes
  exact ⟨y, by simp [low.aarch64.ghash.Ghash.add, hy], hyp⟩

/-- `GhashTable::new` on a CPU with the crypto extension builds a PMULL table
of the key's powers, with `eight_way` what the SHA3 check found and the cell
`LazyVgKey::new` makes. -/
theorem ghash_table_new_spec (h : Std.U128) (tok : low.aarch64.cpu.HaveCryptoExt)
    (htok : low.aarch64.cpu.HaveCryptoExt.check = ok (some tok))
    (o : Option low.aarch64.cpu.HaveSha3) (ho : low.aarch64.cpu.HaveSha3.check = ok o) :
    ∃ t, low.aarch64.ghash.GhashTable.new h = ok (.Pmull t) ∧ TableFor (toPoly h.bv) t ∧ t.eight_way = o ∧
      t.vg = ⟨none, tok⟩ := by
  obtain ⟨t, ht, hf, he, hc⟩ := pmull_new_spec h tok o ho
  exact ⟨t, by simp [low.aarch64.ghash.GhashTable.new, htok, ht], hf, he, hc⟩

end rind.aarch64.pmull

