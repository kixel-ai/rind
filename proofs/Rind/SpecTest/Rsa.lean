module
public import Rind.Exec.RsaTest
public import Rind.Rsa
public import Rind.Pratt
@[expose] public section

/-!
# RSA signatures and OAEP, computed

`Rind.Rsa` states verification as propositions with existential witnesses,
and `rsavp1` and `rsasp1Crt` raise before they reduce. `rsavp1C` and
`rsasp1CrtC` reduce as they square, `pkcs1v15VerifyC` and `pssVerifyC`
decide the two verifications, and `pkcs1v15SignC` and `pssSignC` compute the
two signatures, each proven equal or equivalent to its spec. `oaepDecryptC`
and `oaepEncryptC` compute RSAES-OAEP by the same substitutions. The spec tests (`Rind.SpecTest.Server`) run these.
-/

namespace rind.spec.rsa

theorem natSize_eq (n : Nat) : natSize n = n.size := by
  unfold natSize
  split
  · subst n; rfl
  · rename_i h
    exact Nat.le_antisymm (Nat.lt_size.mpr (Nat.log2_self_le h))
      (Nat.size_le.mpr Nat.lt_log2_self)

theorem octetLenC_eq (n : Nat) : octetLenC n = octetLen n := by
  rw [octetLenC, natSize_eq, octetLen]

theorem rsavp1_eq (n e s : Nat) : rsavp1 n e s = rsavp1C n e s := by
  rw [rsavp1, rsavp1C, powMod_eq n _ s e Nat.lt_log2_self]

theorem emsaPssVerify_iff (H : List Byte → List Byte) (hLen : Nat) (M EM : List Byte) (emBits sLen : Nat) :
    emsaPssVerify H hLen M EM emBits sLen ↔ emsaPssVerifyC H hLen M EM emBits sLen = true := by
  simp [emsaPssVerify, emsaPssVerifyC, and_assoc]

theorem pkcs1v15Verify_iff (n e : Nat) (H : List Byte → List Byte) (digestInfo M S : List Byte) :
    rsassaPkcs1v15Verify n e H digestInfo M S ↔ pkcs1v15VerifyC n e H digestInfo M S = true := by
  rw [rsassaPkcs1v15Verify, pkcs1v15VerifyC, rsavp1_eq, octetLenC_eq]
  simp only [Bool.and_eq_true, beq_iff_eq]
  rcases rsavp1C n e (os2ip S) with _ | m
  · simp
  · rcases h : i2osp m (octetLen n) with _ | EM <;> simp [h]

theorem pssVerify_iff (n e : Nat) (H : List Byte → List Byte) (hLen : Nat) (M S : List Byte)
    (sLen : Nat) : rsassaPssVerify n e H hLen M S sLen ↔ pssVerifyC n e H hLen M S sLen = true := by
  rw [rsassaPssVerify, pssVerifyC, rsavp1_eq, octetLenC_eq, natSize_eq]
  simp only [Bool.and_eq_true, beq_iff_eq]
  rcases rsavp1C n e (os2ip S) with _ | m
  · simp
  · rcases h : i2osp m ((n.size - 1 + 7) / 8) with _ | EM <;> simp [emsaPssVerify_iff, h]

theorem rsasp1Crt_eq (p q dP dQ qInv m : Nat) : rsasp1Crt p q dP dQ qInv m = rsasp1CrtC p q dP dQ qInv m := by
  rw [rsasp1Crt, rsasp1CrtC, powMod_eq p _ m dP Nat.lt_log2_self, powMod_eq q _ m dQ Nat.lt_log2_self]

theorem pkcs1v15Sign_eq (n p q dP dQ qInv : Nat) (H : List Byte → List Byte) (digestInfo M : List Byte) :
    rsassaPkcs1v15Sign n p q dP dQ qInv H digestInfo M = pkcs1v15SignC n p q dP dQ qInv H digestInfo M := by
  simp only [rsassaPkcs1v15Sign, pkcs1v15SignC, rsasp1Crt_eq, octetLenC_eq]

theorem pssSign_eq (n p q dP dQ qInv : Nat) (H : List Byte → List Byte) (hLen : Nat) (M salt : List Byte) :
    rsassaPssSign n p q dP dQ qInv H hLen M salt = pssSignC n p q dP dQ qInv H hLen M salt := by
  simp only [rsassaPssSign, pssSignC, natSize_eq, rsasp1Crt_eq, octetLenC_eq]

theorem oaepDecrypt_eq (n p q dP dQ qInv : Nat) (H : List Byte → List Byte) (hLen : Nat) (L C : List Byte) :
    rsaesOaepDecrypt n p q dP dQ qInv H hLen L C = oaepDecryptC n p q dP dQ qInv H hLen L C := by
  simp only [rsaesOaepDecrypt, oaepDecryptC, rsasp1Crt_eq, octetLenC_eq]

theorem oaepEncrypt_eq (n e : Nat) (H : List Byte → List Byte) (hLen : Nat) (L M seed : List Byte) :
    rsaesOaepEncrypt n e H hLen L M seed = oaepEncryptC n e H hLen L M seed := by
  simp only [rsaesOaepEncrypt, oaepEncryptC, rsavp1_eq, octetLenC_eq]

end rind.spec.rsa
