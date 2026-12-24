module
public import Rind.ExecBytes
public import Rind.Exec.Rsa
public import Mathlib.Data.Nat.Size
@[expose] public section

namespace rind.spec.rsa

/-- `k`, the modulus's length in octets. -/
def octetLen (n : Nat) : Nat :=
  (n.size + 7) / 8

/-- RSASSA-PKCS1-V1_5-VERIFY, section 8.2.2: whether `S` is a valid
signature of `M` under `(n, e)`. -/
def rsassaPkcs1v15Verify (n e : Nat) (H : List Byte → List Byte) (digestInfo M S : List Byte) :
    Prop :=
  let k := octetLen n
  S.length = k ∧ ∃ m, rsavp1 n e (os2ip S) = some m ∧
    ∃ EM, i2osp m k = some EM ∧ emsaPkcs1v15Encode H digestInfo M k = some EM

/-- RSASSA-PSS-SIGN, section 8.1.1, with RSASP1 by the CRT and the salt given:
`S`, or `none` ("encoding error"). The message representative is below
`2^(modBits - 1)`, so below `n`, which is RSASP1's range check. -/
def rsassaPssSign (n p q dP dQ qInv : Nat) (H : List Byte → List Byte) (hLen : Nat) (M salt : List Byte) :
    Option (List Byte) :=
  (emsaPssEncode H hLen M salt (n.size - 1)).bind fun EM =>
    i2osp (rsasp1Crt p q dP dQ qInv (os2ip EM)) (octetLen n)

/-- RSASSA-PKCS1-V1_5-SIGN, section 8.2.1, with RSASP1 by the CRT: `S`, or
`none` ("intended encoded message length too short"). The encoded message
starts with a zero octet, so its representative is below `n`, which is
RSASP1's range check. -/
def rsassaPkcs1v15Sign (n p q dP dQ qInv : Nat) (H : List Byte → List Byte) (digestInfo M : List Byte) :
    Option (List Byte) :=
  (emsaPkcs1v15Encode H digestInfo M (octetLen n)).bind fun EM =>
    i2osp (rsasp1Crt p q dP dQ qInv (os2ip EM)) (octetLen n)

/-- RSASSA-PSS-VERIFY, section 8.1.2: whether `S` is a valid signature of
`M` under `(n, e)` with a salt of `sLen` octets. -/
def rsassaPssVerify (n e : Nat) (H : List Byte → List Byte) (hLen : Nat) (M S : List Byte)
    (sLen : Nat) : Prop :=
  let modBits := n.size
  let emLen := (modBits - 1 + 7) / 8
  S.length = octetLen n ∧ ∃ m, rsavp1 n e (os2ip S) = some m ∧
    ∃ EM, i2osp m emLen = some EM ∧ emsaPssVerify H hLen M EM (modBits - 1) sLen

/-- RSAES-OAEP-DECRYPT, section 7.1.2, with RSADP by the CRT, whose second
form computes what RSASP1's does: the message, or `none` ("decryption
error"). Step 1a's label limit is the caller's. -/
def rsaesOaepDecrypt (n p q dP dQ qInv : Nat) (H : List Byte → List Byte) (hLen : Nat) (L C : List Byte) :
    Option (List Byte) :=
  let k := octetLen n
  if C.length = k ∧ os2ip C < n then
    (i2osp (rsasp1Crt p q dP dQ qInv (os2ip C)) k).bind (emeOaepDecode H hLen L)
  else none

/-- RSAES-OAEP-ENCRYPT, section 7.1.1, with the seed given and RSAEP, which
computes what `rsavp1` does: the ciphertext, or `none` ("message too
long"). Step 1a's label limit is the caller's. -/
def rsaesOaepEncrypt (n e : Nat) (H : List Byte → List Byte) (hLen : Nat) (L M seed : List Byte) :
    Option (List Byte) :=
  let k := octetLen n
  (emeOaepEncode H hLen L M seed k).bind fun EM =>
    (rsavp1 n e (os2ip EM)).bind fun c => i2osp c k

end rind.spec.rsa
