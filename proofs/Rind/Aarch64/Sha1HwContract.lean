module
public import Rind.Aarch64.Sha1NohwContract
@[expose] public section

/-!
# aws-lc's AArch64 crypto-extension SHA-1 entry point

`sha1_block_data_order_hw` keeps the chaining value in v0 and v1 and the
round constants in v16–v19, which it loads from rind's `CONST` table through
ADRP and ADD. It consumes a positive count in x2; the zero-block case belongs
to the Rust dispatcher. The code image is separate from Sail's EL0 data
memory, which holds the table. `Sha1HwRoutine.contract` proves this statement
for any image holding the release words with the table's two relocations
resolved, and `Sha1HwCheck.lean` checks the release symbol, its relocations
and the table, and runs it.
-/

namespace rind.aarch64.sha1Hw
open ArmPilot ArmPilot.Routine VG rind.spec

abbrev W := BitVec 32

/-- FIPS 180-4 §4.2.1's four constants, each in four lanes, as `CONST` holds them. -/
def constants : List W :=
  [0x5a827999, 0x5a827999, 0x5a827999, 0x5a827999, 0x6ed9eba1, 0x6ed9eba1, 0x6ed9eba1, 0x6ed9eba1,
   0x8f1bbcdc, 0x8f1bbcdc, 0x8f1bbcdc, 0x8f1bbcdc, 0xca62c1d6, 0xca62c1d6, 0xca62c1d6, 0xca62c1d6]

/-- The 16-byte frame saves x29 and x30. The routine reads the digest, input
and table before its only stores, the final digest, so each need only be
separate from the frame. -/
structure Pre (a : Machine) (table : Addr) : Prop where
  positive : 0 < (a.x 2).toNat
  size : 64 * (a.x 2).toNat < 2^64
  align : a.sp.toNat % 16 = 0
  stateFrame : Mem.Sep (a.x 0) 20 (a.sp - 16) 16
  dataFrame : Mem.Sep (a.x 1) (64 * (a.x 2).toNat) (a.sp - 16) 16
  tableFrame : Mem.Sep table 64 (a.sp - 16) 16
  table : (elements table 4 16).map (fun q => readLE a.mem q 4) = constants

/-- The only branch is CBNZ at word 110, back to word 9. The four remaining
words include the return. -/
def fetches (a : Machine) : List Addr :=
  elements a.pc 4 9 ++
    (List.replicate (a.x 2).toNat (elements (a.pc + 36) 4 102)).flatten ++
    elements (a.pc + 444) 4 4

/-- Public data addresses in Sail order: the frame, digest and table loads,
every byte of the input, the digest stores and the frame reload. -/
def addresses (a : Machine) (table : Addr) : List Addr :=
  let h := elements (a.x 0) 4 5
  elements (a.sp - 16) 8 2 ++ h ++ elements table 4 16 ++
    ((elements (a.x 1) 64 (a.x 2).toNat).flatMap fun p => elements p 1 64) ++ h ++ [a.sp - 16]

/-- Only the digest and the callee's stack frame may change. -/
def writable (a : Machine) (p : Addr) : Bool :=
  (p - a.x 0).toNat < 20 || (p - (a.sp - 16)).toNat < 16

/-- Functional result, frame, ABI and public data trace through RET. The
routine writes v0–v7 and v16–v22 alone among the vector registers. -/
structure Post (a : Machine) (table : Addr) (b : Machine) : Prop where
  hash : sha1Nohw.digest b (a.x 0) = sha1Nohw.expected a
  frame : ∀ x, writable a x = false → b.mem x = a.mem x
  stack : b.sp = a.sp
  saved : ∀ i, 18 ≤ i → i ≤ 30 → b.x i = a.x i
  vectors : ∀ i, (8 ≤ i ∧ i < 16) ∨ 23 ≤ i → b.z i = a.z i
  vl : b.vl = a.vl
  dit : b.dit = a.dit
  ret : b.pc = a.x 30
  trace : b.trace = a.trace ++ addresses a table

/-- Total correctness with instruction and data traces fixed by public arguments. -/
def Contract (im : Image) (entry table : Addr) : Prop :=
  ∀ a, a.pc = entry → Pre a table → ∃ b, SailExec im a (fetches a) b ∧ Post a table b

end rind.aarch64.sha1Hw
