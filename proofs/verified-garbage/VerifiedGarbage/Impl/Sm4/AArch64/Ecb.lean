module

public import VerifiedGarbage.Impl.Sm4.AArch64.Layers

/-!
# SM4, bitsliced, on AArch64: the round keys and sixteen blocks

What `vg_sm4_prepare_keys` and `vg_sm4_crypt_prepared` (`Prepared.lean`)
run, which ECB (`EcbFew.lean`), CTR, CBC decryption and CFB decryption call:

* The round keys are bitsliced into the table at slot 128, in the order the
  rounds use them (`keys`): `rk₀ … rk₃₁` for encryption, `rk₃₁ … rk₀` for
  decryption (§7.2). Decryption then runs the same rounds as encryption.
* The sixteen blocks in the tail buffer (`crypt16`) are bitsliced, run
  through the 32 rounds (eight times four, the state's words taking the new
  words in turn), and stored back.

`x0` (the schedule), `x3` (the key setup's count, then the table's end),
`x4` (the round key's entry), `x5` and the loop test (`t0`) hold public
values; no address and no branch depends on anything else. The rounds use
only the state, the temporaries and the scratch buffer, so the public
values stay in `x0`–`x4` throughout.
-/

@[expose] public section

namespace VG.Impl.Sm4.AArch64

open VG.AArch64 VG.Impl.Aes.AArch64
open VG.Impl.Sm4 (Lin)

inductive Dir | encrypt | decrypt
  deriving DecidableEq, Repr

/-! ## The round keys -/

/-- `r := ` the address of slot `k`. -/
def slotAddr (r : Reg) (k : Nat) : List Instr := [movR r sb, .addImm .x r r (8 * k)]

/-- The direction's table: its entries from the first or the last, each
64 bytes after or before the one before it (`x1`). -/
def keyStart : Dir → List Instr
  | .encrypt => slotAddr kp tableSlot ++ [.movz .x .x1 64 0]
  | .decrypt => slotAddr kp (tableSlot + 8 * 31) ++ ([.movz .x .x1 0 0, .subImm .x .x1 .x1 64] : List Instr)

/-- A round key, from the word at `x0`, to its entry, and on to the next. -/
def keyBody : List Instr :=
  ([.ldr .w (q 0) .x0 0] : List Instr) ++ keyOne ++
    [.add .x kp kp .x1, .addImm .x .x0 .x0 4, .subImm .x .x3 .x3 1]

/-- The table's entries, from where `keyStart` begins. -/
def keyLoop : Prog isa :=
  .seq (.block [.movz .x .x3 32 0]) (.loop (.block keyBody) (.nonzero .x .x3))

/-! ## Sixteen blocks -/

/-- Four rounds, `kp += 256`, `t0 := kp - x3`. -/
def roundsBody (l : Lin) : Prog isa :=
  .seq (rounds4 l) (.block [.addImm .x kp kp 256, .sub .x t0 kp .x3])

/-- The 32 rounds, with `kp` from the table's start to its end (in `x3`). -/
def rounds (l : Lin) : Prog isa :=
  .seq (.block (slotAddr kp tableSlot)) (.loop (roundsBody l) (.nonzero .x t0))

/-- The sixteen blocks of the tail buffer, in place. -/
def crypt16 : Prog isa := .seq (.block toBs) (.seq (rounds .enc) (.block fromBs))

/-! ## Copying blocks -/

/-- Copy `x17` blocks from `x14` to `x15` (through `t0`). -/
def copyBlocks : Prog isa :=
  .loop (.block [.ldr .x t0 .x14 0, .str .x t0 .x15 0, .ldr .x t0 .x14 8, .str .x t0 .x15 8,
      .addImm .x .x14 .x14 16, .addImm .x .x15 .x15 16, .subImm .x .x17 .x17 1]) (.nonzero .x .x17)

end VG.Impl.Sm4.AArch64
