module

public import VerifiedGarbage.Impl.MlKem.AArch64.Kem
public import VerifiedGarbage.Impl.CallWipe.AArch64
public import VerifiedGarbage.Impl.Zeroize.AArch64Wide
public import VerifiedGarbage.Impl.Sha3.AArch64.EntryS

/-!
# ML-KEM on AArch64: the functions that wipe their working space

Each function of ML-KEM-768 and ML-KEM-1024 taking `scratch` calls the
function named for it and `sfx` (the suffix of its instance), then
`vg_zeroize` on all of `scratch` (`callWipe`): 32768 bytes for ML-KEM-768
and 49152 for ML-KEM-1024, none of whose implementations has a smaller bound
on what it writes there. Each body calls its core with the address of the single-state permutation
`p` in `d8` and those of the two- and three-state permutations `L` in its frame (`entryS`), by
which the core calls them (`callAs`): one core for every instance.
The prehashed encapsulation entry shuffles its arguments before this frame
and calls the ordinary encapsulation core.
-/

@[expose] public section

namespace VG.Impl.MlKem.AArch64.Wipe

open VG.AArch64 VG.Impl.CallWipe.AArch64
open VG.Impl.Sha3.AArch64 (entryS)

/-- A call of the code `body` of the function `fn` with `p`'s address in
`d8` and those of `L` in its frame, then of `vg_zeroize` on the first `n` bytes
of the buffer whose address is in `r`. -/
def wiped (r : Reg) (n : Nat) (fn sfx p : String) (L : List String) (body : Prog isa) : Prog isa :=
  callWipe r n (fn ++ "_body" ++ sfx) (entryS L [(p, .v8)] (fn ++ "_core") body) "vg_zeroize"
    Impl.Zeroize.AArch64.zeroizeWide

/-- Recognize the canonical argument shuffle at generation time and place it
before the entry's frame to share the ordinary encapsulation core. -/
def wipedH (n : Nat) (fn sfx p : String) (L : List String) (body : Prog isa) : Prog isa :=
  match body with
  | .seq (.block is) rest =>
    if is = hArgs then
      callWipe .x5 n ((fn ++ "_h") ++ "_body" ++ sfx)
        (.seq (.block hArgs) (entryS L [(p, .v8)] (fn ++ "_core") rest))
        "vg_zeroize" Impl.Zeroize.AArch64.zeroizeWide
    else wiped .x5 n (fn ++ "_h") sfx p L body
  | _ => wiped .x5 n (fn ++ "_h") sfx p L body

/-- `vg_mlkem768_keygen`. -/
def keyGen (sfx p : String) (L : List String) (body : Prog isa) : Prog isa := wiped .x3 32768 "vg_mlkem768_keygen" sfx p L body

/-- `vg_mlkem768_encaps_h`. -/
def encapsH (sfx p : String) (L : List String) (body : Prog isa) : Prog isa := wipedH 32768 "vg_mlkem768_encaps" sfx p L body

/-- `vg_mlkem768_encaps`. -/
def encaps (sfx p : String) (L : List String) (body : Prog isa) : Prog isa := wiped .x4 32768 "vg_mlkem768_encaps" sfx p L body

/-- `vg_mlkem768_decaps`. -/
def decaps (sfx p : String) (L : List String) (body : Prog isa) : Prog isa := wiped .x3 32768 "vg_mlkem768_decaps" sfx p L body

/-- `vg_mlkem1024_keygen`. -/
def keyGen1024 (sfx p : String) (L : List String) (body : Prog isa) : Prog isa := wiped .x3 49152 "vg_mlkem1024_keygen" sfx p L body

/-- `vg_mlkem1024_encaps_h`. -/
def encapsH1024 (sfx p : String) (L : List String) (body : Prog isa) : Prog isa :=
  wipedH 49152 "vg_mlkem1024_encaps" sfx p L body

/-- `vg_mlkem1024_encaps`. -/
def encaps1024 (sfx p : String) (L : List String) (body : Prog isa) : Prog isa := wiped .x4 49152 "vg_mlkem1024_encaps" sfx p L body

/-- `vg_mlkem1024_decaps`. -/
def decaps1024 (sfx p : String) (L : List String) (body : Prog isa) : Prog isa := wiped .x3 49152 "vg_mlkem1024_decaps" sfx p L body

end VG.Impl.MlKem.AArch64.Wipe
