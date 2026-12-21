module
public import Rind.Armv7.Funs
public import Rind.KeccakStates
public import Batteries.Data.BitVec.Lemmas
@[expose] public section

/-!
# The integer Keccak-f[1600] lane representation on ARMv7

OpenSSL's `KeccakF1600` consumes a pair of 32-bit words for each FIPS 202
lane. Word zero holds the even bits and word one the odd bits, counting
from the least significant bit. The entry and exit conversions here are the
Rust functions that `permute_int` maps over its 25 lanes. The state lemmas
describe these elementwise conversions on lists. They leave the two Rust
array maps and execution of the intervening assembly to be verified.
-/

open Aeneas Aeneas.Std Result rind.spec

namespace rind.armv7.keccakInt

open low.arm.keccak1600_armv4

/-- The two words in memory order. -/
def splitLane (x : BitVec 64) : BitVec 32 × BitVec 32 :=
  (BitVec.ofFnLE fun i => x.getLsbD (2 * i.val),
   BitVec.ofFnLE fun i => x.getLsbD (2 * i.val + 1))

/-- Column parities and the addition of the round constant use wordwise XOR. -/
theorem splitLane_xor (x y : BitVec 64) :
    splitLane (x ^^^ y) = ((splitLane x).1 ^^^ (splitLane y).1,
      (splitLane x).2 ^^^ (splitLane y).2) := by
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp only [splitLane, BitVec.getLsbD_xor, BitVec.getLsbD_ofFnLE, hi, _root_.dite_true]

/-- The BIC operands in χ are in the order `z, y`. -/
theorem splitLane_bic (y z : BitVec 64) :
    splitLane (~~~y &&& z) = ((splitLane z).1 &&& ~~~(splitLane y).1,
      (splitLane z).2 &&& ~~~(splitLane y).2) := by
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp only [splitLane, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofFnLE,
      hi, show 2 * i < 64 by omega, show 2 * i + 1 < 64 by omega, decide_true, Bool.true_and,
      _root_.dite_true, Bool.and_comm]

/-- An even ρ rotation preserves word order. -/
theorem splitLane_rotate_even (x : BitVec 64) (k : Nat) :
    splitLane (x.rotateLeft (2 * k)) =
      ((splitLane x).1.rotateLeft k, (splitLane x).2.rotateLeft k) := by
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp only [splitLane, BitVec.getLsbD_ofFnLE, hi, _root_.dite_true, BitVec.getLsbD_rotateLeft,
      show 2 * i < 64 by omega, show 2 * i + 1 < 64 by omega, decide_true, Bool.true_and] <;>
    split_ifs <;> first | omega | (congr 1; omega)

/-- An odd rotation exchanges the words. In particular θ rotates only
the old odd word by one bit. -/
theorem splitLane_rotate_odd (x : BitVec 64) (k : Nat) :
    splitLane (x.rotateLeft (2 * k + 1)) =
      ((splitLane x).2.rotateLeft (k + 1), (splitLane x).1.rotateLeft k) := by
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp only [splitLane, BitVec.getLsbD_ofFnLE, hi, _root_.dite_true, BitVec.getLsbD_rotateLeft,
      show 2 * i < 64 by omega, show 2 * i + 1 < 64 by omega, decide_true, Bool.true_and] <;>
    split_ifs <;> first | omega | (congr 1; omega)

/-- The fixed-size array passed to the integer routine for one lane. -/
def words (x : BitVec 64) : Std.Array U32 2#usize :=
  Std.Array.make 2#usize [⟨(splitLane x).1⟩, ⟨(splitLane x).2⟩]

private def gather (x : BitVec 32) : BitVec 32 :=
  BitVec.ofFnLE fun i => decide (i.val < 16) && x.getLsbD (2 * i.val)

private def scatter (x : BitVec 32) : BitVec 32 :=
  BitVec.ofFnLE fun i => decide (i.val % 2 = 0) && x.getLsbD (i.val / 2)

private theorem evens_spec (x : U32) : evens x = ok ⟨gather x.bv⟩ := by
  have shift1 (v : U32) : v >>> 1#i32 = ok (⟨v.bv >>> (1 : Nat)⟩ : U32) := rfl
  have shift2 (v : U32) : v >>> 2#i32 = ok (⟨v.bv >>> (2 : Nat)⟩ : U32) := rfl
  have shift4 (v : U32) : v >>> 4#i32 = ok (⟨v.bv >>> (4 : Nat)⟩ : U32) := rfl
  have shift8 (v : U32) : v >>> 8#i32 = ok (⟨v.bv >>> (8 : Nat)⟩ : U32) := rfl
  simp only [evens, lift, bind_ok, shift1, shift2, shift4, shift8, Result.ok.injEq]
  apply congrArg (fun z => (⟨z⟩ : U32))
  simp only [UScalar.bv_and, UScalar.bv_or]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change i < 32 at hi
  interval_cases i <;> simp +ground only [_root_.dite_true, gather, BitVec.getLsbD_ofFnLE,
    BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight,
    Bool.and_false, Bool.and_true, Bool.false_or, Bool.or_false, Bool.false_and, Bool.true_and]

private theorem spread_spec (x : U32) : spread x = ok ⟨scatter x.bv⟩ := by
  have shift1 (v : U32) : v <<< 1#i32 = ok (⟨v.bv <<< (1 : Nat)⟩ : U32) := rfl
  have shift2 (v : U32) : v <<< 2#i32 = ok (⟨v.bv <<< (2 : Nat)⟩ : U32) := rfl
  have shift4 (v : U32) : v <<< 4#i32 = ok (⟨v.bv <<< (4 : Nat)⟩ : U32) := rfl
  have shift8 (v : U32) : v <<< 8#i32 = ok (⟨v.bv <<< (8 : Nat)⟩ : U32) := rfl
  simp only [spread, lift, bind_ok, shift1, shift2, shift4, shift8, Result.ok.injEq]
  apply congrArg (fun z => (⟨z⟩ : U32))
  simp only [UScalar.bv_and, UScalar.bv_or]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change i < 32 at hi
  interval_cases i <;> simp +ground only [_root_.dite_true, scatter, BitVec.getLsbD_ofFnLE,
    BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    Bool.and_false, Bool.and_true, Bool.false_or, Bool.or_false, Bool.false_and, Bool.true_and]

/-- The input conversion writes the even bits first, then the odd bits. -/
theorem interleave_spec (x : U64) : interleave x = ok (words x.bv) := by
  have shr (v : U32) : v >>> 1#i32 = ok (⟨v.bv >>> (1 : Nat)⟩ : U32) := rfl
  have shl (v : U32) : v <<< 16#i32 = ok (⟨v.bv <<< (16 : Nat)⟩ : U32) := rfl
  have high : x >>> 32#i32 = ok (⟨x.bv >>> (32 : Nat)⟩ : U64) := rfl
  simp only [interleave, lift, bind_ok, high, shr, shl, evens_spec]
  let lo := x.bv.setWidth 32
  let hi := (x.bv >>> 32).setWidth 32
  have h : (gather lo ||| (gather hi <<< 16),
      gather (lo >>> 1) ||| (gather (hi >>> 1) <<< 16)) = splitLane x.bv := by
    apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi' <;>
      interval_cases i <;> simp +ground only [lo, hi, splitLane, gather, BitVec.getLsbD_or,
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofFnLE, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_ushiftRight, _root_.dite_true, Bool.true_and, Bool.false_and,
        Bool.false_or, Bool.or_false]
  rw [words, ← h]
  rfl

/-- The output conversion recovers any lane from its two words. -/
theorem deinterleave_spec (x : BitVec 64) : deinterleave (words x) = ok ⟨x⟩ := by
  have first : (words x).index_usize 0#usize = ok ⟨(splitLane x).1⟩ := rfl
  have second : (words x).index_usize 1#usize = ok ⟨(splitLane x).2⟩ := rfl
  have shl (v : U32) : v <<< 1#i32 = ok (⟨v.bv <<< (1 : Nat)⟩ : U32) := rfl
  have shr (v : U32) : v >>> 16#i32 = ok (⟨v.bv >>> (16 : Nat)⟩ : U32) := rfl
  have high (v : U64) : v <<< 32#i32 = ok (⟨v.bv <<< (32 : Nat)⟩ : U64) := rfl
  simp only [deinterleave, first, second, lift, bind_ok, high, shr, shl, spread_spec, Result.ok.injEq]
  apply congrArg (fun z => (⟨z⟩ : U64))
  simp only [UScalar.bv_or, UScalar.cast, BitVec.zeroExtend, U32.bv, U64.bv]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change i < 64 at hi
  interval_cases i <;> simp +ground only [scatter, splitLane, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofFnLE, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, _root_.dite_true, _root_.dite_false, Bool.true_and, Bool.false_and,
    Bool.false_or, Bool.or_false]

/-- Converting all 25 input lanes produces the interleaved state in FIPS order. -/
theorem interleave_state (s : Std.Array U64 25#usize) :
    s.val.mapM interleave = ok ((lanes s).map words) := by
  unfold lanes
  induction s.val with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons, interleave_spec, ih, bind_tc_ok, pure_tc_eq, List.map_cons]

/-- Decoding the interleaved result specified for the integer routine gives
the shared permutation on lanes and FIPS 202's output bit string. -/
theorem deinterleave_keccak (s : Std.Array U64 25#usize) :
    ((keccak 24 (lanes s)).map words).mapM deinterleave ⦃ r =>
      r.map (·.bv) = keccak 24 (lanes s) ∧
      lanesToString (r.map (·.bv)) = Spec.SHA3.KECCAK_f (lanesToString (lanes s)) ⦄ := by
  have decode (l : List (BitVec 64)) :
      (l.map words).mapM deinterleave = ok (l.map fun x => (⟨x⟩ : U64)) := by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.mapM_cons, deinterleave_spec, ih, bind_tc_ok, pure_tc_eq]
  simp only [decode, WP.spec_ok, List.map_map]
  exact ⟨List.map_id _, (congrArg lanesToString (List.map_id _)).trans (keccak_eq_KECCAK_f _)⟩

end rind.armv7.keccakInt
