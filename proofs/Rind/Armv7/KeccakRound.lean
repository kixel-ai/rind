module
public import Rind.Armv7.Keccak
public section

/-!
# The arithmetic of OpenSSL's integer ARMv7 Keccak round

Both halves of `.Lkeccak_round2x` in `openssl/keccak1600-armv4.s` use
the same word equations. Keep the RORs folded into BIC and EOR, including
the rotations of the *result* of BIC. The equations start at the loaded
words and end at the words stored. Relating these to instruction execution,
register allocation and stack addresses is a separate obligation.
-/

open rind.spec

namespace rind.armv7.keccakInt

/-- An interleaved lane in increasing address order. -/
abbrev Pair := BitVec 32 × BitVec 32

private def eor (x y : Pair) : Pair := (x.1 ^^^ y.1, x.2 ^^^ y.2)
private def bic (x y : Pair) : Pair := (x.1 &&& ~~~y.1, x.2 &&& ~~~y.2)
private def ror (i j : Nat) (x : Pair) : Pair := (x.1.rotateRight i, x.2.rotateRight j)

-- Inputs to each row are the five θ results in π order. A swap accounts
-- for an odd ρ offset, including words loaded in reverse order.
private def row0 (rc a b c d e : Pair) : List Pair :=
  let b := ror 10 10 b
  let c := ror 10 11 c.swap
  let d := d.swap
  [eor rc (eor (bic c b) a),
   eor b (ror 21 22 (bic d (ror 11 10 c))),
   eor c (ror 25 25 (bic e (ror 28 29 d))),
   eor (bic a (ror 25 25 e)) (ror 21 22 d),
   eor (bic b a) (ror 25 25 e)]

private def row1 (a b c d e : Pair) : List Pair :=
  let c := ror 30 31 c.swap
  let d := ror 9 10 d.swap
  let e := ror 1 2 e.swap
  [eor (bic c (ror 22 22 b)) (ror 18 18 a),
   eor (bic d c) (ror 22 22 b),
   eor (bic e d) c,
   eor d (ror 18 18 (bic a (ror 14 14 e))),
   eor e (ror 22 22 (bic b (ror 28 28 a)))]

private def row2 (a b c d e : Pair) : List Pair :=
  let a := ror 31 0 a.swap
  let c := c.swap
  let d := ror 28 28 d
  let e := ror 23 23 e
  [eor a (ror 19 20 (bic c (ror 10 9 b))),
   eor (bic d (ror 19 20 c)) (ror 29 29 b),
   eor (bic e d) (ror 19 20 c),
   eor (bic a e) d,
   eor e (ror 29 29 (bic b (ror 3 3 a)))]

private def row3 (a b c d e : Pair) : List Pair :=
  let a := a.swap
  let c := ror 27 27 c
  let d := ror 24 25 d.swap
  let e := ror 4 4 e
  [eor (bic c (ror 14 14 b)) (ror 18 19 a),
   eor (bic d c) (ror 14 14 b),
   eor (bic e d) c,
   eor d (ror 18 19 (bic a (ror 14 13 e))),
   eor e (ror 14 14 (bic b (ror 4 5 a)))]

private def row4 (a b c d e : Pair) : List Pair :=
  let b := ror 4 5 b.swap
  let c := ror 12 13 c.swap
  let d := ror 11 12 d.swap
  [eor (bic c b) (ror 1 1 a),
   eor (bic d c) b,
   eor c (ror 31 31 (bic e (ror 1 1 d))),
   eor d (ror 1 1 (bic a (ror 30 30 e))),
   eor (bic b (ror 1 1 a)) (ror 31 31 e)]

private theorem ror_bic (x y : BitVec 32) (n : Nat) :
    (x &&& ~~~y).rotateRight n = x.rotateRight n &&& ~~~(y.rotateRight n) := by
  ext i
  simp only [BitVec.getElem_rotateRight, BitVec.getElem_and, BitVec.getElem_not]
  split <;> rfl

private theorem ror_ror (x : BitVec 32) (m n : Nat) :
    (x.rotateRight m).rotateRight n = x.rotateRight ((m + n) % 32) := by
  ext i
  simp only [BitVec.getElem_rotateRight, Nat.mod_mod]
  split_ifs <;> congr 1 <;> omega

private theorem ror_zero (x : BitVec 32) : x.rotateRight 0 = x := by
  ext i hi
  simp [BitVec.getElem_rotateRight, hi]

private theorem rol_ror (x : BitVec 32) (n : Nat) :
    x.rotateLeft n = x.rotateRight ((32 - n % 32) % 32) := by
  ext i
  simp only [BitVec.getElem_rotateLeft, BitVec.getElem_rotateRight]
  split_ifs <;> congr 1 <;> omega

private theorem split_rol (x : BitVec 64) (n : Nat) :
    splitLane (x.rotateLeft n) =
      if n % 2 = 0 then ((splitLane x).1.rotateLeft (n / 2), (splitLane x).2.rotateLeft (n / 2))
      else ((splitLane x).2.rotateLeft (n / 2 + 1), (splitLane x).1.rotateLeft (n / 2)) := by
  split
  · simpa only [show 2 * (n / 2) = n by omega] using splitLane_rotate_even x (n / 2)
  · simpa only [show 2 * (n / 2) + 1 = n by omega] using splitLane_rotate_odd x (n / 2)

private def chi (a b c d e : BitVec 64) :=
  [a ^^^ (~~~b &&& c), b ^^^ (~~~c &&& d), c ^^^ (~~~d &&& e),
   d ^^^ (~~~e &&& a), e ^^^ (~~~a &&& b)]

private theorem row0_spec (rc a b c d e : BitVec 64) :
    row0 (splitLane rc) (splitLane a) (splitLane b) (splitLane c) (splitLane d) (splitLane e) =
      ((chi (a.rotateLeft 0) (b.rotateLeft 44) (c.rotateLeft 43) (d.rotateLeft 21) (e.rotateLeft 14)).modify
        0 (· ^^^ rc)).map splitLane := by
  simp +ground only [row0, chi, List.modify_zero_cons, List.map_cons, List.map_nil, splitLane_xor,
    splitLane_bic, split_rol, ite_true, ite_false, eor, bic, ror, Prod.swap, rol_ror, ror_bic, ror_ror,
    ror_zero, BitVec.xor_comm]

private theorem row1_spec (a b c d e : BitVec 64) :
    row1 (splitLane a) (splitLane b) (splitLane c) (splitLane d) (splitLane e) =
      (chi (a.rotateLeft 28) (b.rotateLeft 20) (c.rotateLeft 3) (d.rotateLeft 45) (e.rotateLeft 61)).map splitLane := by
  simp +ground only [row1, chi, List.map_cons, List.map_nil, splitLane_xor, splitLane_bic,
    split_rol, ite_true, ite_false, eor, bic, ror, Prod.swap, rol_ror, ror_bic, ror_ror, BitVec.xor_comm]

private theorem row2_spec (a b c d e : BitVec 64) :
    row2 (splitLane a) (splitLane b) (splitLane c) (splitLane d) (splitLane e) =
      (chi (a.rotateLeft 1) (b.rotateLeft 6) (c.rotateLeft 25) (d.rotateLeft 8) (e.rotateLeft 18)).map splitLane := by
  simp +ground only [row2, chi, List.map_cons, List.map_nil, splitLane_xor, splitLane_bic,
    split_rol, ite_true, ite_false, eor, bic, ror, Prod.swap, rol_ror, ror_bic, ror_ror, ror_zero, BitVec.xor_comm]

private theorem row3_spec (a b c d e : BitVec 64) :
    row3 (splitLane a) (splitLane b) (splitLane c) (splitLane d) (splitLane e) =
      (chi (a.rotateLeft 27) (b.rotateLeft 36) (c.rotateLeft 10) (d.rotateLeft 15) (e.rotateLeft 56)).map splitLane := by
  simp +ground only [row3, chi, List.map_cons, List.map_nil, splitLane_xor, splitLane_bic,
    split_rol, ite_true, ite_false, eor, bic, ror, Prod.swap, rol_ror, ror_bic, ror_ror, BitVec.xor_comm]

private theorem row4_spec (a b c d e : BitVec 64) :
    row4 (splitLane a) (splitLane b) (splitLane c) (splitLane d) (splitLane e) =
      (chi (a.rotateLeft 62) (b.rotateLeft 55) (c.rotateLeft 39) (d.rotateLeft 41) (e.rotateLeft 2)).map splitLane := by
  simp +ground only [row4, chi, List.map_cons, List.map_nil, splitLane_xor, splitLane_bic,
    split_rol, ite_true, ite_false, eor, bic, ror, Prod.swap, rol_ror, ror_bic, ror_ror, BitVec.xor_comm]

private def parity (a b c d e : Pair) := eor (eor (eor (eor a b) c) d) e
private def delta (a b : Pair) := eor a (ror 31 0 b.swap)

/-- The five output rows written by either half of `.Lkeccak_round2x`. -/
def round (rc : Pair) (s : List Pair) : List Pair :=
  -- r4–r9 already hold lanes 22–24 on entry. Their columns end with row 0.
  let c0 := parity s[0]! s[5]! s[10]! s[15]! s[20]!
  let c1 := parity s[1]! s[6]! s[11]! s[16]! s[21]!
  let c2 := parity s[22]! s[7]! s[12]! s[17]! s[2]!
  let c3 := parity s[23]! s[8]! s[13]! s[18]! s[3]!
  let c4 := parity s[24]! s[9]! s[14]! s[19]! s[4]!
  let d0 := delta c4 c1
  let d1 := delta c0 c2
  let d2 := delta c1 c3
  let d3 := delta c2 c4
  let d4 := delta c3 c0
  row0 rc (eor s[0]! d0) (eor s[6]! d1) (eor s[12]! d2) (eor s[18]! d3) (eor s[24]! d4) ++
  row1 (eor s[3]! d3) (eor s[9]! d4) (eor s[10]! d0) (eor s[16]! d1) (eor s[22]! d2) ++
  row2 (eor s[1]! d1) (eor s[7]! d2) (eor s[13]! d3) (eor s[19]! d4) (eor s[20]! d0) ++
  row3 (eor s[4]! d4) (eor s[5]! d0) (eor s[11]! d1) (eor s[17]! d2) (eor s[23]! d3) ++
  row4 (eor s[2]! d2) (eor s[8]! d3) (eor s[14]! d4) (eor s[15]! d0) (eor s[21]! d1)

private theorem eor_split (a b : BitVec 64) :
    eor (splitLane a) (splitLane b) = splitLane (a ^^^ b) := (splitLane_xor a b).symm

private theorem delta_split (a b : BitVec 64) :
    delta (splitLane a) (splitLane b) = splitLane (a ^^^ b.rotateLeft 1) := by
  rw [splitLane_xor, splitLane_rotate_odd b 0]
  simp +ground only [delta, eor, ror, Prod.swap, rol_ror, ror_zero]

/-- The interleaved round computes the shared permutation's round for any round constant. -/
theorem round_spec (rc : BitVec 64) (s : List (BitVec 64)) (hs : s.length = 25) :
    round (splitLane rc) (s.map splitLane) = (keccakRound rc s).map splitLane := by
  have get (i : Nat) (hi : i < 25) : (s.map splitLane)[i]! = splitLane s[i]! := by
    rw [getElem!_pos _ i (by simpa [hs] using hi), getElem!_pos _ i (by omega), List.getElem_map]
  have lastColumns (a b c d e : BitVec 64) :
      parity (splitLane e) (splitLane b) (splitLane c) (splitLane d) (splitLane a) =
        splitLane (a ^^^ (b ^^^ (c ^^^ (d ^^^ e)))) := by
    simp only [parity, eor_split]
    congr 1
    ac_rfl
  simp (disch := decide) only [round, get,
    lastColumns s[2]!, lastColumns s[3]!, lastColumns s[4]!]
  simp only [parity, eor_split, BitVec.xor_assoc]
  simp only [delta_split, eor_split, row0_spec, row1_spec, row2_spec, row3_spec, row4_spec]
  rfl

end rind.armv7.keccakInt
