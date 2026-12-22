module
public import Rind.Exec.Curve448Group
public import Rind.Exec.Nist
public import Rind.Exec.Sha3
public import Rind.Exec.PowMod
public import Rind.Exec.Encoding
@[expose] public section

namespace rind.spec

open rind.exec

instance : DecidablePred ed448OnCurve := fun P => by unfold ed448OnCurve; infer_instance

open rind.curve448_group

def ed448ScalarC (seed : List Byte) : Nat :=
  curve448Clamp (leNumC ((shake256 seed 114).take 56))

/-- RFC 8032 §5.2.3 candidate decompression of `n` before checking curve membership and encoding. -/
def ed448Candidate (n : Nat) : Ed448Point :=
  let p := p448
  let y := n % 2 ^ 455
  let y2 := y * y % p
  let u := (1 + p - y2) % p
  let v := (1 + 39081 * y2) % p
  let w := u * nist.invC p v % p
  let x0 := powMod p 448 w ((p + 1) / 4)
  let x := if x0 % 2 = n / 2 ^ 455 % 2 then x0 else (p - x0) % p
  ((x : Int), (y : Int))

/-- Executable `ed448Decode`: returns `some P` iff `n` is a valid canonical point encoding. -/
def ed448DecodeC (n : Nat) : Option Ed448Point :=
  let P := ed448Candidate n
  if ed448OnCurve P ∧ ed448Encode P = n then some P else none

/-- Convert a projective representation `(X, Y, Z)` back to canonical affine `Ed448Point`. -/
def projToAffineC (P : Nat × Nat × Nat) : Ed448Point :=
  let (X, Y, Z) := P
  let zInv := nist.invC p448 (Z % p448)
  (((X % p448 * zInv % p448 : Nat) : Int), ((Y % p448 * zInv % p448 : Nat) : Int))

/-- Fast executable untwisted Edwards448 addition. -/
def ed448AddC (P Q : Ed448Point) : Ed448Point :=
  projToAffineC (projAddNat (P.1.toNat, P.2.toNat, 1) (Q.1.toNat, Q.2.toNat, 1))

/-- Fuelled executable scalar multiplication. -/
def ed448PowFuel (P : Ed448Point) (fuel n : Nat) : Ed448Point :=
  projToAffineC (projMulNat (P.1.toNat, P.2.toNat, 1) fuel n)

/-- Fast executable untwisted Edwards448 scalar multiplication (`O(log n)` projective steps + 1 inversion). -/
def ed448PowC (P : Ed448Point) (n : Nat) : Ed448Point :=
  ed448PowFuel P (n.log2 + 1) n

/-- Executable `ed448PublicKey`. -/
def ed448PublicKeyC (seed : List Byte) : List Byte :=
  leBytesC 57 (ed448Encode (ed448PowC ed448B (ed448ScalarC seed)))

/-- Executable `ed448Sign`. -/
def ed448SignC (seed msg : List Byte) : List Byte :=
  let h := shake256 (seed) 114
  let prefixBytes := h.drop 57
  let r := leNumC (shake256 (ed448Dom4Pure ++ prefixBytes ++ msg) 114) % n448
  let R := leBytesC 57 (ed448Encode (ed448PowC ed448B r))
  let pubKey := ed448PublicKeyC seed
  let k := leNumC (shake256 (ed448Dom4Pure ++ R ++ pubKey ++ msg) 114) % n448
  R ++ leBytesC 57 ((k * ed448ScalarC seed + r) % n448)

/-- Executable core of `ed448Verifies`, taking the decoded `R` option directly. -/
def ed448VerifiesOpt (A : Ed448Point) (len s k : Nat) (opt : Option Ed448Point) : Bool :=
  if len = 114 then
    if s < n448 then
      opt.elim false fun R =>
        ed448PowC (ed448PowC ed448B s) 4 == ed448PowC (ed448AddC R (ed448PowC A k)) 4
    else false
  else false

/-- Executable `ed448Verifies`. -/
def ed448VerifiesC (A : Ed448Point) (key msg sig : List Byte) : Bool :=
  let k := leNumC (shake256 (ed448Dom4Pure ++ (sig.take 57) ++ key ++ msg) 114) % n448
  ed448VerifiesOpt A sig.length (leNumC (sig.drop 57)) k (ed448DecodeC (leNumC (sig.take 57)))

/-- Executable check whether `[n]A = (0, 1)`. -/
def ed448IsOrderDivC (n : Nat) (A : Ed448Point) : Bool :=
  ed448PowC A n == ed448Id

/-- Executable small-order check: true iff `[4]A = (0, 1)`. -/
abbrev ed448IsSmallOrderC (A : Ed448Point) : Bool :=
  ed448IsOrderDivC 4 A

end rind.spec
