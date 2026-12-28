module
public import ArmPilot.Generated.Execute
public import ArmPilot.Step
@[expose] public section

/-!
# Release code on Arm's machine

`Machine` and `step` model one instruction in `ArmPilot`, Rind's unaudited
slice of Arm's Sail model. See `proofs/docs/aarch64-sail.md` for what remains
to justify it. `Code.Loaded` describes the image a linker makes of a routine's
words and `Code.Runs` describes its execution.

`admin/linked-words` checks `AddressWords` and the direct calls in a link of
rind's own release build.
-/

open ArmPilot
namespace rind.aarch64

/-- The instruction word at each address, and the address of each symbol. -/
structure Image where
  fetch : BitVec 64 → Option (BitVec 32)
  symbols : String → BitVec 64

/-- A machine and the image it fetches from. -/
structure Running where
  image : Image
  cpu : Machine

/-- From `a` the machine executes the words at exactly `pcs`, each at its own
PC, and stops at `z`. -/
def Image.Runs (im : Image) (a : Machine) : List (BitVec 64) → Machine → Prop
  | [], z => z = a
  | pc :: pcs, z => a.pc = pc ∧ ∃ w b, im.fetch pc = some w ∧ step execute w a = some b ∧ im.Runs b pcs z

/-- Part of a routine, in address order. The linker fills in the last two. -/
inductive Piece where
  | words (ws : List (BitVec 32))
  /-- ADRP and ADD, which load the address `offset` bytes into `symbol` into register `d`. -/
  | address (d : BitVec 5) (symbol : String) (offset : Nat)
  /-- BL to `symbol`. -/
  | call (symbol : String)

/-- A routine's code, and that of each function it calls, directly or through
another. An inline block has no RET. -/
structure Code where
  body : List Piece
  callees : List (String × List Piece) := []
  inline : Bool := false

/-- The two words a linker leaves at `pc` to load `p` into `d`: ADRP with the
signed page offset and ADD with the low twelve bits, or NOP and ADR, to which
lld relaxes them by default when `p` is in ADR's reach of the second word. -/
inductive AddressWords (d : BitVec 5) (pc p : BitVec 64) : BitVec 32 → BitVec 32 → Prop
  | relocated (q : BitVec 21) : (pc >>> 12) + q.signExtend 64 = p >>> 12 → AddressWords d pc p
      (1#1 ++ q.extractLsb' 0 2 ++ 0b10000#5 ++ q.extractLsb' 2 19 ++ d)
      (0b1001000100#10 ++ p.extractLsb' 0 12 ++ d ++ d)
  | relaxed (q : BitVec 21) : pc + 4 + q.signExtend 64 = p → AddressWords d pc p
      0xd503201f (0#1 ++ q.extractLsb' 0 2 ++ 0b10000#5 ++ q.extractLsb' 2 19 ++ d)

/-- How many words it has. -/
def Piece.size : Piece → Nat
  | .words ws => ws.length
  | .address .. => 2
  | .call _ => 1

/-- `im` holds the piece at `p` as a linker leaves it. A BL reaches its callee
itself, with no veneer. -/
def Image.HoldsPiece (im : Image) (p : BitVec 64) : Piece → Prop
  | .words ws => ∀ i w, ws[i]? = some w → im.fetch (p + .ofNat 64 (4 * i)) = some w
  | .address d symbol offset => ∃ w w', AddressWords d p (im.symbols symbol + .ofNat 64 offset) w w' ∧
      im.fetch p = some w ∧ im.fetch (p + 4) = some w'
  | .call symbol => ∃ q : BitVec 26, im.fetch p = some (0b100101#6 ++ q) ∧
      p + (q ++ 0#2).signExtend 64 = im.symbols symbol

/-- It holds the pieces from `p` on. -/
def Image.Holds (im : Image) : List Piece → BitVec 64 → Prop
  | [], _ => True
  | piece :: rest, p => im.HoldsPiece p piece ∧ im.Holds rest (p + .ofNat 64 (4 * piece.size))

namespace Code
variable (c : Code)

/-- The routine is at `p`, and each function it calls at its symbol. -/
structure Loaded (im : Image) (p : BitVec 64) : Prop where
  body : im.Holds c.body p
  callees : ∀ f ∈ c.callees, im.Holds f.2 (im.symbols f.1)

/-- How many words the routine has. -/
def size : Nat := (c.body.map Piece.size).sum

/-- Where a run from `a` ends: at a function's return address, or at the first
word after an inline block. -/
def exit (a : Machine) : BitVec 64 := if c.inline then a.pc + .ofNat 64 (4 * c.size) else a.x 30

/-- The machine's own run to that address. -/
def Runs (s : Running) (pcs : List (BitVec 64)) (u : Running) : Prop :=
  s.image.Runs s.cpu pcs u.cpu ∧ u.cpu.pc = c.exit s.cpu

/-- Runs from one address in one image, of machines that agree on `Pub`, fetch
the same PCs and access the same data addresses. -/
def ConstantTime (Pre : Running → Prop) (Pub : Machine → Machine → Prop) : Prop :=
  ∀ im a b, c.Loaded im a.pc → b.pc = a.pc → Pre ⟨im, a⟩ → Pre ⟨im, b⟩ → Pub a b →
    ∃ pcs data x y, c.Runs ⟨im, a⟩ pcs ⟨im, x⟩ ∧ c.Runs ⟨im, b⟩ pcs ⟨im, y⟩ ∧
      x.trace = a.trace ++ data ∧ y.trace = b.trace ++ data

end Code
end rind.aarch64
