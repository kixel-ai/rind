module
public import Rind.CallDesc
@[expose] public section

/-!
# The memory a call may read and write

**Trusted.** The rules that run a release build on an audited machine name a
call's buffers this way, whatever that machine calls its memory:
`Rind.Aarch64.Aapcs64` on Arm's Sail model and `Rind.X86_64.Kraken.Call` on
Kraken. `Rind.CallBuffersProof` relates them to our instruction model's regions.
-/

namespace rind.abi

/-- The `len` bytes from `base`, wrapping modulo 2⁶⁴. -/
structure Buffer where
  base : BitVec 64
  len : Nat

def Buffer.Has (b : Buffer) (p : BitVec 64) : Prop := (p - b.base).toNat < b.len
def Buffer.Apart (b c : Buffer) : Prop := ∀ p, b.Has p → ¬ c.Has p

section
variable {R : Type} (args : List (R × Arg)) (addr : R → BitVec 64)

/-- The buffers that `args` lets the code only read, by where their pointers are. -/
def shared : List Buffer := args.filterMap fun
  | (r, .ref bytes _) => some ⟨addr r, bytes.length⟩
  | _ => none

/-- The buffers that it lets the code write. -/
def writable : List Buffer := args.filterMap fun
  | (r, .refMut bytes _) => some ⟨addr r, bytes.length⟩
  | (r, .out size _) => some ⟨addr r, size⟩
  | _ => none
end

def held (m : BitVec 64 → BitVec 8) (buffers : List Buffer) : List (BitVec 8) :=
  buffers.flatMap fun b => memoryBytes m b.base b.len

end rind.abi
