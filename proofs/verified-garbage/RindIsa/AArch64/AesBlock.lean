module
public import RindIsa.AArch64
@[expose] public section

/-! Single-block AES. The one-block wrappers take the input in x0 and
schedule in x1. Encryption writes to x2, decryption back to x0. -/

namespace Rind.AArch64.AesBlock
open VG VG.AArch64

def key (i : Nat) : Instr := .vg (.ldrq .v1 .x1 (16 * i))

def roundOp (dec : Bool) : Instr :=
  .vg (.vop (if dec then .aesd .v0 .v1 else .aese .v0 .v1))

def mix (dec : Bool) : Instr :=
  .vg (.vop (if dec then .aesimc .v0 .v0 else .aesmc .v0 .v0))

def middle (dec : Bool) : Nat → List Instr
  | 0 => []
  | i + 1 => middle dec i ++ [key i, roundOp dec, mix dec]

def dest (dec : Bool) : Reg := if dec then .x0 else .x2

def prog (dec : Bool) (rounds : Nat) : Prog isa :=
  .block ([.vg (.ldrq .v0 .x0 0)] ++ middle dec (rounds - 1) ++
    [key (rounds - 1), roundOp dec, key rounds, .vg (.vop (.logic .eor .v0 .v0 .v1)),
      .vg (.strq .v0 (dest dec) 0)])

/-- Invert a schedule in place. Register i holds output key i until all
the reads finish, so no store can clobber an input. -/
def slot : Nat → VReg
  | 0 => .v16
  | i + 1 => (slot i).succ

def prepare (n : Nat) : Nat → List Instr
  | 0 => []
  | i + 1 => prepare n i ++ [.vg (.ldrq (slot i) .x0 (16 * (n - i)))] ++
      (if i = 0 ∨ i = n then [] else [.vg (.vop (.aesimc (slot i) (slot i)))])

def save : Nat → List Instr
  | 0 => []
  | i + 1 => save i ++ [.vg (.strq (slot i) .x0 (16 * i))]

def invert (n : Nat) : Prog isa := .block (prepare n (n + 1) ++ save (n + 1))

/-- AES-128 KeyExpansion. Keep the RotWord shuffle in v1 and zero in v2. -/
def init128 : List Instr :=
  [.vg (.ldrq .v0 .x0 0), .vg (.movz .w .x2 0x0e0d 0), .vg (.movk .w .x2 0x0c0f 1),
   .vg (.vop (.dup .s4 .v1 .x2)), .vg (.vop (.movi0 .v2))]

def rc (i : Nat) : BitVec 16 := [1,2,4,8,16,32,64,128,27,54][i]!

def advance128 (i : Nat) : List Instr :=
  [.vg (.vop (.tbl .v3 .v0 .v1)), .vg (.movz .w .x2 (rc i) 0),
   .vg (.vop (.ext .v4 .v2 .v0 12)), .vg (.vop (.dup .s4 .v5 .x2)),
   .vg (.vop (.aese .v3 .v2)), .vg (.vop (.logic .eor .v0 .v0 .v4)),
   .vg (.vop (.ext .v4 .v2 .v0 8)), .vg (.vop (.logic .eor .v0 .v0 .v5)),
   .vg (.vop (.logic .eor .v0 .v0 .v4)), .vg (.vop (.logic .eor .v0 .v0 .v3))]

def emit128 (i : Nat) : List Instr := [.vg (.strq .v0 .x1 (16 * i))]

def expand128 : Nat → List Instr
  | 0 => init128 ++ emit128 0
  | i + 1 => expand128 i ++ advance128 i ++ emit128 (i + 1)

def schedule128 : Prog isa := .block (expand128 10)

end Rind.AArch64.AesBlock
