module
public import Rind.Leakage
public import Rind.VgMlKemSpec
public import Rind.VgChaCha20Poly1305
public import VerifiedGarbage.Spec.MlKem.EncapsH
public import VerifiedGarbage.Spec.ChaCha20Poly1305.Contract
public import VerifiedGarbage.Spec.ChaCha20.Contract
public import VerifiedGarbage.Spec.Poly1305.Contract
public import VerifiedGarbage.Spec.Aes.Contract
public import VerifiedGarbage.Spec.EcKey.P256
public import VerifiedGarbage.Spec.Ecdh.Generic
public import VerifiedGarbage.Spec.Ecdsa.Verify.Generic
@[expose] public section
namespace rind.leakage
open VG

def project {M : ISA} (c : Contract M) : Inputs M := ⟨c.pre, c.pub⟩

theorem checkEk_eq {M : ISA} (A : Abi M) :
    checkEkContract A = project (VG.Spec.MlKem.checkEkContract A) := rfl

theorem keyGen_eq {M : ISA} (A : Abi M) (stack : Nat) :
    keyGenContract A stack = project (VG.Spec.MlKem.keyGenContract A stack) := by
  rw [← show VG.Spec.Sha3.sha3_512 = spec.sha3_512 from funext spec.vgMlKem.vg_sha3_512]
  rfl

theorem encapsH_eq {M : ISA} (A : Abi M) (stack : Nat) :
    encapsHContract A stack = project (VG.Spec.MlKem.encapsHContract A stack) := by
  rw [← show VG.Spec.Sha3.sha3_256 = spec.sha3_256 from funext spec.vgMlKem.vg_sha3_256]
  rfl

theorem openZero_eq {M : ISA} (A : Abi M) (stack : Nat) :
    openZeroContract A stack = project (VG.Spec.ChaCha20Poly1305.openZeroContract A stack) := by
  have h : openLeak A.ptrBits = VG.Spec.ChaCha20Poly1305.openLeak A.ptrBits := by
    funext key nonce aad al data len tag m
    unfold openLeak VG.Spec.ChaCha20Poly1305.openLeak
    rw [spec.vg.vgOpen_eq _ _ _ _ _ (by simp [VG.Spec.Poly1305.bytesAt]) (by simp [VG.Spec.Poly1305.bytesAt])]
    simp only [bytes, VG.Spec.Poly1305.bytesAt]
    have e (b : Bool) (x : List (BitVec 8)) : (if b then some x else none).isSome = b := by cases b <;> rfl
    exact congrArg (fun b : Bool => [if b then 1 else 0]) (e _ _).symm
  rw [openZeroContract, h]
  rfl

theorem chacha20Init_eq {M : ISA} (A : Abi M) (stack : Nat) :
    chacha20InitContract A stack = project (VG.Spec.ChaCha20.initContract A stack) := rfl

theorem chacha20Apply_eq {M : ISA} (A : Abi M) (stack : Nat) :
    chacha20ApplyContract A stack = project (VG.Spec.ChaCha20.applyContract A stack) := rfl

theorem poly1305Update_eq {M : ISA} (A : Abi M) (stack : Nat) :
    poly1305UpdateContract A stack = project (VG.Spec.Poly1305.updateContract A stack) := rfl

theorem aesExpandKey_eq {M : ISA} (A : Abi M) (stack : Nat) :
    aesExpandKeyContract A stack = project (VG.Spec.Aes.expandKeyContract A stack) := rfl

theorem exchange_eq {M : ISA} (A : Abi M) (stack : Nat) :
    exchangeContract A stack =
      project (VG.Spec.Ecdh.Instance.exchangeContract VG.Spec.EcKey.P256.inst A stack 1024) := rfl

theorem publicKey_eq (I : VG.Spec.EcKey.Instance) {M : ISA} (A : Abi M) (stack : Nat) :
    publicKeyContract I.curve.len A stack = project (I.publicKeyContract A stack) := rfl

theorem verifyHash_eq (I : VG.Spec.Ecdsa.Instance) {M : ISA} (A : Abi M) (stack : Nat) :
    verifyHashContract I.curve.len A stack = project (I.verifyHashContract A stack 1024) := rfl
end rind.leakage
