module
public import Rind.Exec.Upstream
public import Rind.Exec.Sha2
public import Rind.Exec.PowMod
public import Rind.Exec.Encoding
@[expose] public section

namespace rind.spec

open rind.exec

instance : DecidablePred edOnCurve := fun P => by unfold edOnCurve; infer_instance

def ed25519ScalarC (seed : List Byte) : Nat :=
  edClamp (leNumC ((sha2.sha512 seed).take 32))

/-- A square root of -1 mod p: 2^((p - 1) / 4). -/
def sqrtM1 : Nat := 19681161376707505956807079304988542015446066515923890162744021073123829784752

/-- The point RFC 8032 section 5.1.3 decodes `n` to, before its checks. -/
def edCandidate (n : Nat) : EdPoint :=
  let p := p25519
  let y := n % 2 ^ 255
  let u := (y * y + (p - 1)) % p
  let v := (d25519 * (y * y % p) + 1) % p
  let w := u * nist.invC p v % p
  let r := powMod p 256 w ((p + 3) / 8)
  let x0 := if r * r % p = w then r else r * sqrtM1 % p
  let x := if x0 % 2 = n / 2 ^ 255 % 2 then x0 else (p - x0) % p
  ((x : Int), (y : Int))

/-- `edDecode`, computed: the candidate, if it is a point of the group that
encodes as `n`. -/
def decodeC (n : Nat) : Option EdPoint :=
  let P := edCandidate n
  if edOnCurve P ∧ edEncode P = n then some P else none

/-- `ed25519PublicKey`, over the group power `pow`. -/
def publicKeyWith (pow : EdPoint → Nat → EdPoint) (seed : List Byte) : List Byte :=
  leBytesC 32 (edEncode (pow edB (ed25519ScalarC seed)))

/-- `ed25519Sign`, over the group power `pow`. -/
def signWith (pow : EdPoint → Nat → EdPoint) (seed msg : List Byte) : List Byte :=
  let r := leNumC (sha2.sha512 ((sha2.sha512 seed).drop 32 ++ msg)) % n25519
  let R := leBytesC 32 (edEncode (pow edB r))
  let k := leNumC (sha2.sha512 (R ++ publicKeyWith pow seed ++ msg)) % n25519
  R ++ leBytesC 32 ((k * ed25519ScalarC seed + r) % n25519)

/-- `ed25519Verifies`, decided, over the group power `pow` and product `mul`. -/
def verifiesWith (pow : EdPoint → Nat → EdPoint) (mul : EdPoint → EdPoint → EdPoint) (A : EdPoint)
    (key msg sig : List Byte) : Bool :=
  sig.length == 64 && decide (leNumC (sig.drop 32) < n25519) &&
    leNumC (sig.take 32) ==
      edEncode (mul (pow (edNeg A) (leNumC (sha2.sha512 (sig.take 32 ++ key ++ msg)) % n25519))
        (pow edB (leNumC (sig.drop 32))))

end rind.spec
