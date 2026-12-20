module
public import Rind.Armv7.KeccakRound
@[expose] public section

/-!
# OpenSSL's integer Keccak-f[1600] loop

`.Lkeccak_round2x` reads two constants per iteration. The first round
writes the temporary state at SP + 240, the second writes back at SP.
The byte offset at SP + 444 advances by 16 before the unsigned comparison
with 192. This proves the loop on the contents of the two buffers, leaving
the machine's loads, stores and control flow to the AArch32 proof.
-/

open rind.spec

namespace rind.armv7.keccakInt

/-- The two little-endian words stored at each successive lane address. -/
def storePairs (s : List Pair) : List (BitVec 8) :=
  s.flatMap fun p => p.1.toLEBytes ++ p.2.toLEBytes

/-- Reassemble a little-endian word. -/
def readWord (bytes : List (BitVec 8)) : BitVec 32 :=
  (BitVec.fromLEBytes bytes).setWidth 32

/-- Load a lane or round constant from its byte offset. -/
def loadPair (bytes : List (BitVec 8)) (offset : Nat) : Pair :=
  let b := bytes.drop offset
  (readWord (b.take 4), readWord ((b.drop 4).take 4))

/-- Loading any lane at its eight-byte stride recovers its two original words. -/
theorem loadPair_storePairs (s : List Pair) (i : Nat) (hi : i < s.length) :
    loadPair (storePairs s) (8 * i) = s[i] := by
  have read (w : BitVec 32) : readWord w.toLEBytes = w := by
    rw [readWord, BitVec.fromLEBytes_toLEBytes (by decide : 32 % 8 = 0)]
    ext j
    simp
  induction s generalizing i with
  | nil => simp at hi
  | cons p s ih =>
    have he : p.1.toLEBytes.length = 4 := by simp [BitVec.toLEBytes_length]
    have ho : p.2.toLEBytes.length = 4 := by simp [BitVec.toLEBytes_length]
    cases i with
    | zero =>
      simp only [loadPair, storePairs, Nat.mul_zero, List.drop_zero, List.flatMap_cons,
        List.append_assoc, List.take_left' he, List.drop_left' he, List.take_left' ho, read,
        List.getElem_cons_zero, Prod.mk.eta]
    | succ i =>
      have h : (p.1.toLEBytes ++ p.2.toLEBytes).length = 8 := by simp [he, ho]
      simp only [loadPair, storePairs, List.flatMap_cons, Nat.mul_succ, Nat.add_comm (8 * i),
        ← List.drop_drop, List.drop_left' h, List.getElem_cons_succ]
      exact ih i (by simpa using hi)

/-- The 24 pairs of words in `.Lkeccak_iotas32`. -/
def iotas : List Pair :=
  [(1, 0x00000000), (0, 0x00000089), (0, 0x8000008b), (0, 0x80008080),
   (1, 0x0000008b), (1, 0x00008000), (1, 0x80008088), (1, 0x80000082),
   (0, 0x0000000b), (0, 0x0000000a), (1, 0x00008082), (0, 0x00008003),
   (1, 0x0000808b), (1, 0x8000000b), (1, 0x8000008a), (1, 0x80000081),
   (0, 0x80000081), (0, 0x80000008), (0, 0x00000083), (0, 0x80008003),
   (1, 0x80008088), (0, 0x80000088), (1, 0x00008000), (0, 0x80008082)]

-- Drift check on the source directives. The release-object anchor belongs
-- to the assembly proof.
#guard
  let source := include_str "../../../rind/src/low/arm/openssl/keccak1600-armv4.s"
  let lines := iotas.map fun (a, b) => s!".long\t0x{a.toHex.toLower}, 0x{b.toHex.toLower}\n"
  source.contains (".Lkeccak_iotas32:\n" ++ String.join lines ++ ".size\t.Lkeccak_iotas32,")

/-- The literal table is FIPS 202's round constants in interleaved form. -/
theorem iotas_spec : iotas = keccakRoundConstants.map splitLane := by decide +kernel

/-- Every in-bounds eight-byte load reads the two words of its round constant. -/
theorem iota_spec (i : Nat) (hi : i < 24) :
    loadPair (storePairs iotas) (8 * i) = splitLane keccakRoundConstants[i]! := by
  have h : i < keccakRoundConstants.length := hi
  rw [iotas_spec, loadPair_storePairs _ _ (by simpa using h), List.getElem_map, getElem!_pos keccakRoundConstants i h]

/-- Advance the 32-bit counter past the two constants without wrapping. -/
theorem advance (off : BitVec 32) (h : off.toNat < 192) :
    (off + 16).toNat = off.toNat + 16 := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change off.toNat + 16 < 2^32; omega)]
  rfl

/-- The two successive round bodies, followed by CMP and BLO. -/
def rounds (off : BitVec 32) (s : List Pair) (_h : off.toNat < 192) : List Pair :=
  let tmp := round (loadPair (storePairs iotas) off.toNat) s
  let out := round (loadPair (storePairs iotas) (off.toNat + 8)) tmp
  if more : (off + 16).toNat < 192 then rounds (off + 16) out more else out
termination_by 192 - off.toNat
decreasing_by rw [advance off _h]; omega

/-- At the back edge each 16 bytes consumed correspond to two completed rounds. -/
theorem rounds_spec (s : List (BitVec 64)) (hs : s.length = 25)
    (off : BitVec 32) (h : off.toNat < 192) (p : Nat) (hp : off.toNat = 16 * p) :
    rounds off ((keccak (2 * p) s).map splitLane) h = (keccak 24 s).map splitLane := by
  have len (n : Nat) : (keccak n s).length = 25 := by
    cases n with
    | zero => exact hs
    | succ n => rfl
  have step (n : Nat) (hn : n < 24) :
      round (loadPair (storePairs iotas) (8 * n)) ((keccak n s).map splitLane) =
        (keccak (n + 1) s).map splitLane := by
    rw [iota_spec n hn, round_spec _ _ (len _)]
    rfl
  rw [rounds]
  have first : off.toNat = 8 * (2 * p) := by omega
  have second : 8 * (2 * p) + 8 = 8 * (2 * p + 1) := by omega
  simp only [first, second, step (2 * p) (by omega), step (2 * p + 1) (by omega)]
  split
  · rename_i more
    rw [show 2 * p + 1 + 1 = 2 * (p + 1) by omega]
    exact rounds_spec s hs (off + 16) more (p + 1) (by rw [advance off h]; omega)
  · rename_i done
    rw [advance off h] at done
    rw [show 2 * p + 1 + 1 = 24 by omega]
termination_by 192 - off.toNat
decreasing_by rw [advance off h]; omega

/-- The 25 lanes copied by the five ten-word transfers on entry and return. -/
def loadState (bytes : List (BitVec 8)) : List Pair :=
  (List.range 25).map fun i => loadPair bytes (8 * i)

/-- Loading a complete interleaved state preserves its lane order. -/
theorem loadState_storePairs (s : List Pair) (hs : s.length = 25) :
    loadState (storePairs s) = s := by
  apply List.ext_getElem (by simp [loadState, hs])
  intro i _ hi
  simp only [loadState, List.getElem_map, List.getElem_range, loadPair_storePairs s i hi]

/-- Contents of the caller's buffer after the integer permutation. -/
def permuteBytes (bytes : List (BitVec 8)) : List (BitVec 8) :=
  storePairs (rounds 0 (loadState bytes) (by decide))

/-- The integer loop maps the input buffer to the interleaved FIPS 202 result. -/
theorem permuteBytes_spec (s : List (BitVec 64)) (hs : s.length = 25) :
    permuteBytes (storePairs (s.map splitLane)) = storePairs ((keccak 24 s).map splitLane) := by
  rw [permuteBytes, loadState_storePairs _ (by simpa)]
  exact congrArg storePairs (rounds_spec s hs 0 (by decide) 0 rfl)

open Aeneas Aeneas.Std Result low.arm.keccak1600_armv4

/-- Convert the two words returned per lane to the array `deinterleave` takes. -/
def asWords (p : Pair) : Std.Array U32 2#usize :=
  Std.Array.make 2#usize [⟨p.1⟩, ⟨p.2⟩]

/-- The elementwise Rust conversions around the byte permutation compute KECCAK-f.
The Rust array maps and the FFI call still need their own refinements. -/
theorem interleaved_spec (s : Std.Array U64 25#usize) :
    (do
      let input ← s.val.mapM interleave
      let bytes := input.flatMap fun w => w.val.flatMap fun x => x.bv.toLEBytes
      ((loadState (permuteBytes bytes)).map asWords).mapM deinterleave) ⦃ r =>
      r.map (·.bv) = keccak 24 (lanes s) ∧
      lanesToString (r.map (·.bv)) = Spec.SHA3.KECCAK_f (lanesToString (lanes s)) ⦄ := by
  have pack : (List.map words (lanes s)).flatMap (fun w => w.val.flatMap fun x => x.bv.toLEBytes) =
      storePairs ((lanes s).map splitLane) := by
    simp only [storePairs, List.flatMap_map, words, Array.make_val,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have len : (keccak 24 (lanes s)).length = 25 := rfl
  rw [interleave_state, bind_ok, pack]
  dsimp only
  rw [permuteBytes_spec _ (by simp),
    loadState_storePairs _ (by simpa using len), List.map_map]
  exact deinterleave_keccak s

end rind.armv7.keccakInt
