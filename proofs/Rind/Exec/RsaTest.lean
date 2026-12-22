module
public import Rind.Exec.Rsa
public import Rind.Exec.PowMod
@[expose] public section

open rind.exec

namespace rind.spec.rsa

/-- The number of significant bits, zero for zero. -/
def natSize (n : Nat) : Nat := if n = 0 then 0 else Nat.log2 n + 1

/-- RFC 8017's k, computed from the highest set bit. -/
def octetLenC (n : Nat) := (natSize n + 7) / 8

/-- `rsavp1`, by square-and-multiply mod `n`. -/
def rsavp1C (n e s : Nat) : Option Nat :=
  if s < n then some (powMod n (e.log2 + 1) s e) else none

/-- `emsaPssVerify`, decided, computing `DB` once: an instance unfolded from
the proposition substitutes its `let`s, which hashes MGF1 again for each
byte of the padding it checks. -/
def emsaPssVerifyC (H : List Byte → List Byte) (hLen : Nat) (M EM : List Byte) (emBits sLen : Nat) :
    Bool :=
  let mHash := H M
  let emLen := EM.length
  let top := 8 * emLen - emBits
  let maskedDB := EM.take (emLen - hLen - 1)
  let H' := (EM.drop (emLen - hLen - 1)).take hLen
  let dbMask := mgf1 H hLen H' (emLen - hLen - 1)
  let DB := (List.zipWith (· ^^^ ·) maskedDB dbMask).modifyHead
    fun b => b &&& BitVec.ofNat 8 (2 ^ (8 - top) - 1)
  let psLen := emLen - hLen - sLen - 2
  let salt := DB.drop (emLen - hLen - 1 - sLen)
  decide (hLen + sLen + 2 ≤ emLen) && EM.getLast? == some 0xbc &&
    decide ((maskedDB.headD 0).toNat < 2 ^ (8 - top)) && (DB.take psLen).all (· == 0x00) &&
    DB[psLen]? == some 0x01 && H (List.replicate 8 0x00 ++ mHash ++ salt) == H'

/-- `rsassaPkcs1v15Verify`, decided. -/
def pkcs1v15VerifyC (n e : Nat) (H : List Byte → List Byte) (digestInfo M S : List Byte) : Bool :=
  let k := octetLenC n
  S.length == k &&
    match rsavp1C n e (os2ip S) with
    | none => false
    | some m =>
      match i2osp m k with
      | none => false
      | some EM => emsaPkcs1v15Encode H digestInfo M k == some EM

/-- `rsassaPssVerify`, decided. -/
def pssVerifyC (n e : Nat) (H : List Byte → List Byte) (hLen : Nat) (M S : List Byte) (sLen : Nat) :
    Bool :=
  let modBits := natSize n
  let emLen := (modBits - 1 + 7) / 8
  S.length == octetLenC n &&
    match rsavp1C n e (os2ip S) with
    | none => false
    | some m =>
      match i2osp m emLen with
      | none => false
      | some EM => emsaPssVerifyC H hLen M EM (modBits - 1) sLen

/-- `rsasp1Crt`, by square-and-multiply mod each prime. -/
def rsasp1CrtC (p q dP dQ qInv m : Nat) : Nat :=
  let s₁ := powMod p (dP.log2 + 1) m dP
  let s₂ := powMod q (dQ.log2 + 1) m dQ
  let h := (((s₁ : Int) - s₂) * qInv % (p : Int)).toNat
  s₂ + q * h

/-- `rsassaPkcs1v15Sign`, by `rsasp1CrtC`. -/
def pkcs1v15SignC (n p q dP dQ qInv : Nat) (H : List Byte → List Byte) (digestInfo M : List Byte) :
    Option (List Byte) :=
  (emsaPkcs1v15Encode H digestInfo M (octetLenC n)).bind fun EM =>
    i2osp (rsasp1CrtC p q dP dQ qInv (os2ip EM)) (octetLenC n)

/-- `rsassaPssSign`, by `rsasp1CrtC`. -/
def pssSignC (n p q dP dQ qInv : Nat) (H : List Byte → List Byte) (hLen : Nat) (M salt : List Byte) :
    Option (List Byte) :=
  (emsaPssEncode H hLen M salt (natSize n - 1)).bind fun EM =>
    i2osp (rsasp1CrtC p q dP dQ qInv (os2ip EM)) (octetLenC n)

/-- `rsaesOaepDecrypt`, by `rsasp1CrtC`. -/
def oaepDecryptC (n p q dP dQ qInv : Nat) (H : List Byte → List Byte) (hLen : Nat) (L C : List Byte) :
    Option (List Byte) :=
  let k := octetLenC n
  if C.length = k ∧ os2ip C < n then
    (i2osp (rsasp1CrtC p q dP dQ qInv (os2ip C)) k).bind (emeOaepDecode H hLen L)
  else none

/-- `rsaesOaepEncrypt`, by `rsavp1C`. -/
def oaepEncryptC (n e : Nat) (H : List Byte → List Byte) (hLen : Nat) (L M seed : List Byte) :
    Option (List Byte) :=
  let k := octetLenC n
  (emeOaepEncode H hLen L M seed k).bind fun EM =>
    (rsavp1C n e (os2ip EM)).bind fun c => i2osp c k

end rind.spec.rsa
