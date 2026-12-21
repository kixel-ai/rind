module

public import VerifiedGarbage.Impl.MlKem.AArch64.Wipe
public import VerifiedGarbage.Impl.MlKem.AArch64.Kem16P
public import VerifiedGarbage.Impl.MlKem.AArch64.FixedHash
public import VerifiedGarbage.Impl.MlKem.AArch64.OptimizedUsing
public import VerifiedGarbage.Impl.MlKem.AArch64.Encode
public import VerifiedGarbage.Impl.MlKem1024.AArch64.KeyGen
public import VerifiedGarbage.Impl.MlKem1024.AArch64.CheckEk
public import VerifiedGarbage.Impl.Scrub.AArch64.Writes
public import VerifiedGarbage.Impl.Scrub.AArch64


/-!
# ML-KEM on AArch64: the functions as emitted

Key generation, encapsulation (hashing the key, or with `H(ek)` given) and
decapsulation of ML-KEM-768 and ML-KEM-1024 with paired sampling, over the
single-state Keccak-f[1600] implementation `c` they call and with the SHA-3
extension's two- and three-state functions or the baseline's (`sha3`): each
is its code, which calls its body and wipes `scratch` (`Wipe`), then its
cleanup, which clears the registers the code may write and zeroes its 192
bytes of stack (`scrubOfC`), so that it returns without secret residue. `sfx`
is the suffix of the instance, which names its body.

`vg_mlkem768_check_ek` and `vg_mlkem1024_check_ek` have no stack and no
secrets but in the registers they clear.
-/

@[expose] public section

namespace VG.Impl.MlKem.AArch64.Fn

open VG.AArch64
open VG.Impl.Scrub.AArch64 (scrubOfC withClears)

/-- The two- and three-state permutations: the SHA-3 extension's, or the baseline's. -/
def perms (sha3 : Bool) : List String :=
  [Impl.Sha3.AArch64.Neon.X2.name sha3, Impl.Sha3.AArch64.Hybrid.X3.name sha3]

/-- `PRF₂` and `SamplePolyCBD₂`, with the polynomial stored with 16 bits,
hashing with the fixed hash over `c`. -/
def prf (c : Impl.Sha3.AArch64.Callee) : Nat → Nat → Prog isa := fun N off =>
  Optimized.prfCbdUsing (FixedHash.code c .x28 KEM.ST KEM.WK 136 31 [⟨.x28, KEM.RB, 33⟩] [⟨.x28, KEM.PB, 128⟩]) N off

/-- `vg_mlkem768_keygen`. -/
def keyGen (sfx : String) (sha3 : Bool) (c : Impl.Sha3.AArch64.Callee) : Prog isa :=
  scrubOfC 192 32 (Wipe.keyGen sfx c.name (perms sha3) (Kem16P.keyGen (via := true) sha3 (FixedHash.code c) c lay768))

/-- `vg_mlkem768_encaps`. -/
def encaps (sfx : String) (sha3 : Bool) (c : Impl.Sha3.AArch64.Callee) : Prog isa :=
  scrubOfC 192 32 (Wipe.encaps sfx c.name (perms sha3) (Kem16P.encaps (via := true) sha3 (FixedHash.code c) (prf c) lay768))

/-- `vg_mlkem768_encaps_h`. -/
def encapsH (sfx : String) (sha3 : Bool) (c : Impl.Sha3.AArch64.Callee) : Prog isa :=
  scrubOfC 192 32 (Wipe.encapsH sfx c.name (perms sha3) (Kem16P.encapsH (via := true) sha3 (FixedHash.code c) (prf c) lay768))

/-- `vg_mlkem768_decaps`. -/
def decaps (sfx : String) (sha3 : Bool) (c : Impl.Sha3.AArch64.Callee) : Prog isa :=
  scrubOfC 192 32 (Wipe.decaps sfx c.name (perms sha3) (Kem16P.decaps (via := true) sha3 (FixedHash.code c) (prf c) lay768))

/-- `vg_mlkem1024_keygen`. -/
def keyGen1024 (sfx : String) (sha3 : Bool) (c : Impl.Sha3.AArch64.Callee) : Prog isa :=
  scrubOfC 192 32 (Wipe.keyGen1024 sfx c.name (perms sha3) (Kem16P.keyGen (via := true) sha3 (FixedHash.code c) c Impl.MlKem1024.AArch64.lay1024))

/-- `vg_mlkem1024_encaps`. -/
def encaps1024 (sfx : String) (sha3 : Bool) (c : Impl.Sha3.AArch64.Callee) : Prog isa :=
  scrubOfC 192 32
    (Wipe.encaps1024 sfx c.name (perms sha3) (Kem16P.encaps (via := true) sha3 (FixedHash.code c) (prf c) Impl.MlKem1024.AArch64.lay1024))

/-- `vg_mlkem1024_encaps_h`. -/
def encapsH1024 (sfx : String) (sha3 : Bool) (c : Impl.Sha3.AArch64.Callee) : Prog isa :=
  scrubOfC 192 32
    (Wipe.encapsH1024 sfx c.name (perms sha3) (Kem16P.encapsH (via := true) sha3 (FixedHash.code c) (prf c) Impl.MlKem1024.AArch64.lay1024))

/-- `vg_mlkem1024_decaps`. -/
def decaps1024 (sfx : String) (sha3 : Bool) (c : Impl.Sha3.AArch64.Callee) : Prog isa :=
  scrubOfC 192 32
    (Wipe.decaps1024 sfx c.name (perms sha3) (Kem16P.decaps (via := true) sha3 (FixedHash.code c) (prf c) Impl.MlKem1024.AArch64.lay1024))

/-- `vg_mlkem768_check_ek`, then the registers it leaves cleared. -/
def checkEk : Prog isa :=
  withClears [.x9, .x10] [.v0, .v1, .v2, .v3, .v16, .v19, .v20] none Impl.MlKem.AArch64.checkEk

/-- `vg_mlkem1024_check_ek`, then the registers it leaves cleared. -/
def checkEk1024 : Prog isa :=
  withClears [.x9, .x10] [.v0, .v1, .v2, .v3, .v16, .v19, .v20] none Impl.MlKem1024.AArch64.checkEk

end VG.Impl.MlKem.AArch64.Fn
