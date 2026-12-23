module
@[expose] public section

/-!
# Keccak-f[1600] on lanes

s2n-bignum's Keccak spec, `keccak_spec.ml` at the revision rind transliterates
(aa59eba4), in which its Keccak routines' theorems are stated: the state as 25
64-bit lanes in row-major order, lane `5 * y + x` holding FIPS 202's `A[x, y]`.
`keccak_eq_KECCAK_f` proves its 24 rounds FIPS 202's `KECCAK-f[1600]`, as
SymCrypt's transliteration defines it, on the string whose bits are the lanes'
in order, each least significant bit first (FIPS 202 section 3.1.2).
-/

namespace rind.spec

/-- `round_constants`. -/
def keccakRoundConstants : List (BitVec 64) :=
  [0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
   0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
   0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
   0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
   0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
   0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

/-- `rho8_constant`, the byte shuffle x86_64's four-way routine rotates by 8 with. -/
def keccakRho8 : List (BitVec 64) :=
  [0x0605040302010007, 0x0E0D0C0B0A09080F, 0x1615141312111017, 0x1E1D1C1B1A19181F]

/-- `rho56_constant`, the byte shuffle x86_64's four-way routine rotates by 56 with. -/
def keccakRho56 : List (BitVec 64) :=
  [0x0007060504030201, 0x080F0E0D0C0B0A09, 0x1017161514131211, 0x181F1E1D1C1B1A19]

/-- `keccak_round`: one round, its lanes named `Axy` for `A[x, y]`. HOL Light's
`^^` associates to the right, as the parentheses here do. -/
@[inline] def keccakRoundWith {α : Type} [XorOp α] [AndOp α] [Complement α]
    (rot : α → Nat → α) (RCi : α) (lane : Nat → α) : List α :=
  let A00 := lane 0
  let A10 := lane 1
  let A20 := lane 2
  let A30 := lane 3
  let A40 := lane 4
  let A01 := lane 5
  let A11 := lane 6
  let A21 := lane 7
  let A31 := lane 8
  let A41 := lane 9
  let A02 := lane 10
  let A12 := lane 11
  let A22 := lane 12
  let A32 := lane 13
  let A42 := lane 14
  let A03 := lane 15
  let A13 := lane 16
  let A23 := lane 17
  let A33 := lane 18
  let A43 := lane 19
  let A04 := lane 20
  let A14 := lane 21
  let A24 := lane 22
  let A34 := lane 23
  let A44 := lane 24
  let C0 := A00 ^^^ (A01 ^^^ (A02 ^^^ (A03 ^^^ A04)))
  let C1 := A10 ^^^ (A11 ^^^ (A12 ^^^ (A13 ^^^ A14)))
  let C2 := A20 ^^^ (A21 ^^^ (A22 ^^^ (A23 ^^^ A24)))
  let C3 := A30 ^^^ (A31 ^^^ (A32 ^^^ (A33 ^^^ A34)))
  let C4 := A40 ^^^ (A41 ^^^ (A42 ^^^ (A43 ^^^ A44)))
  let D0 := C4 ^^^ rot C1 1
  let D1 := C0 ^^^ rot C2 1
  let D2 := C1 ^^^ rot C3 1
  let D3 := C2 ^^^ rot C4 1
  let D4 := C3 ^^^ rot C0 1
  let At00 := A00 ^^^ D0
  let At01 := A01 ^^^ D0
  let At02 := A02 ^^^ D0
  let At03 := A03 ^^^ D0
  let At04 := A04 ^^^ D0
  let At10 := A10 ^^^ D1
  let At11 := A11 ^^^ D1
  let At12 := A12 ^^^ D1
  let At13 := A13 ^^^ D1
  let At14 := A14 ^^^ D1
  let At20 := A20 ^^^ D2
  let At21 := A21 ^^^ D2
  let At22 := A22 ^^^ D2
  let At23 := A23 ^^^ D2
  let At24 := A24 ^^^ D2
  let At30 := A30 ^^^ D3
  let At31 := A31 ^^^ D3
  let At32 := A32 ^^^ D3
  let At33 := A33 ^^^ D3
  let At34 := A34 ^^^ D3
  let At40 := A40 ^^^ D4
  let At41 := A41 ^^^ D4
  let At42 := A42 ^^^ D4
  let At43 := A43 ^^^ D4
  let At44 := A44 ^^^ D4
  let B00 := rot At00 0
  let B01 := rot At30 28
  let B02 := rot At10 1
  let B03 := rot At40 27
  let B04 := rot At20 62
  let B10 := rot At11 44
  let B11 := rot At41 20
  let B12 := rot At21 6
  let B13 := rot At01 36
  let B14 := rot At31 55
  let B20 := rot At22 43
  let B21 := rot At02 3
  let B22 := rot At32 25
  let B23 := rot At12 10
  let B24 := rot At42 39
  let B30 := rot At33 21
  let B31 := rot At13 45
  let B32 := rot At43 8
  let B33 := rot At23 15
  let B34 := rot At03 41
  let B40 := rot At44 14
  let B41 := rot At24 61
  let B42 := rot At04 18
  let B43 := rot At34 56
  let B44 := rot At14 2
  [(B00 ^^^ (~~~B10 &&& B20)) ^^^ RCi,
   B10 ^^^ (~~~B20 &&& B30),
   B20 ^^^ (~~~B30 &&& B40),
   B30 ^^^ (~~~B40 &&& B00),
   B40 ^^^ (~~~B00 &&& B10),
   B01 ^^^ (~~~B11 &&& B21),
   B11 ^^^ (~~~B21 &&& B31),
   B21 ^^^ (~~~B31 &&& B41),
   B31 ^^^ (~~~B41 &&& B01),
   B41 ^^^ (~~~B01 &&& B11),
   B02 ^^^ (~~~B12 &&& B22),
   B12 ^^^ (~~~B22 &&& B32),
   B22 ^^^ (~~~B32 &&& B42),
   B32 ^^^ (~~~B42 &&& B02),
   B42 ^^^ (~~~B02 &&& B12),
   B03 ^^^ (~~~B13 &&& B23),
   B13 ^^^ (~~~B23 &&& B33),
   B23 ^^^ (~~~B33 &&& B43),
   B33 ^^^ (~~~B43 &&& B03),
   B43 ^^^ (~~~B03 &&& B13),
   B04 ^^^ (~~~B14 &&& B24),
   B14 ^^^ (~~~B24 &&& B34),
   B24 ^^^ (~~~B34 &&& B44),
   B34 ^^^ (~~~B44 &&& B04),
   B44 ^^^ (~~~B04 &&& B14)]

def keccakRound (RCi : BitVec 64) (Alist : List (BitVec 64)) : List (BitVec 64) :=
  keccakRoundWith BitVec.rotateLeft RCi (fun i => Alist[i]!)

/-- `keccak`: `n` rounds, round `i` with the `i`th constant. -/
def keccak : Nat → List (BitVec 64) → List (BitVec 64)
  | 0, l => l
  | n + 1, l => keccakRound keccakRoundConstants[n]! (keccak n l)

/-! The same round on machine words. Keep the state in this representation
between rounds. Zero rotation is separate because machine shifts mask their count. -/

@[inline] private def rotl64 (x : UInt64) (n : Nat) : UInt64 :=
  if n = 0 then UInt64.ofBitVec (x.toBitVec.rotateLeft 0)
  else (x <<< n.toUInt64) ||| (x >>> (64 - n.toUInt64))

private def keccakWords : Nat → List UInt64 → List UInt64
  | 0, l => l
  | n + 1, l =>
    let a := keccakWords n l
    keccakRoundWith rotl64 (UInt64.ofBitVec keccakRoundConstants[n]!) (fun i => a[i]!)

private theorem keccakWords_eq (n : Nat) (l : List UInt64) :
    (keccakWords n l).map UInt64.toBitVec = keccak n (l.map UInt64.toBitVec) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have lane (a : List UInt64) :
        (fun i : Nat => (a.map UInt64.toBitVec)[i]!) = fun i => a[i]!.toBitVec := by
      funext i
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem!_eq_getElem?_getD]
      cases a[i]? <;> rfl
    rw [keccakWords, keccak, ← ih, keccakRound, lane]
    rfl

@[no_expose] def keccakC (n : Nat) (l : List (BitVec 64)) : List (BitVec 64) :=
  (keccakWords n (l.map UInt64.ofBitVec)).map UInt64.toBitVec

@[csimp] theorem compile_keccak : keccak = keccakC := by
  funext n l
  simp [keccakC, keccakWords_eq, List.map_map, Function.comp_def]

end rind.spec
