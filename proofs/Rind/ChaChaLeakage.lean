module
public import Rind.Leakage
public import Rind.Exec.Rfc8439
@[expose] public section

namespace rind.leakage

open VG

def openLeak (pb : Nat) : Curry (openSig.words pb) (Mem → List Nat) :=
  fun key nonce aad al data len tag m =>
    [if (spec.chacha20poly1305.open (bytes m key 32) (bytes m nonce 12) (bytes m aad al.toNat)
        (bytes m data len.toNat) (bytes m tag 16)).2 then 1 else 0]

def openZeroContract {M : ISA} (A : Abi M) (stack : Nat) : Inputs M :=
  inputs A stack openSig (leak := some (openLeak A.ptrBits))

end rind.leakage
