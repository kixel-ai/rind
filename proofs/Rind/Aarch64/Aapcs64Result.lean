module
public import Rind.Aarch64.Aapcs64
@[expose] public section

/-!
# Calls that return more than their buffers

**Trusted.** Some code returns an integer, writes a buffer that Rust drops, or
takes one Rust pointer twice. `CallDesc.callWith` adds these to
`CallDesc.call` and keeps the rest of what `Rind.Aarch64.Aapcs64` says.

The generators write `value` and `copies` from the Rust, and refuse a wrapper
that does anything else with what the code returns. They write a copy exactly
where the call passes one buffer's pointer twice.
`Rind.Aarch64.Aapcs64ResultProof` proves that every such call has an entry
state and a result, and that with nothing added it is `CallDesc.call`.
-/

open Aeneas.Std ArmPilot
namespace rind.aarch64.aapcs64
open abi

/-- Code whose Rust declaration returns `ρ` leaves it in the low bits of x1 and
x0, x1 above x0. AAPCS64 leaves the bits above `ρ`'s own unspecified, so `read`
drops them and no `value` can use one. -/
class Returns (ρ : Type) where
  read : BitVec 128 → ρ

instance : Returns Unit := ⟨fun _ => ()⟩
instance {ty : UScalarTy} : Returns (UScalar ty) := ⟨fun x => ⟨x.setWidth ty.numBits⟩⟩
instance {ty : IScalarTy} : Returns (IScalar ty) := ⟨fun x => ⟨x.setWidth ty.numBits⟩⟩

variable {α β ρ : Type} [Layout β] [Returns ρ]

/-- Each copy is in a register of its own, and of an argument. -/
def Copied (d : CallDesc β) (copies : List (Fin 31 × Fin 31)) : Bool :=
  let args := d.args.map (·.1)
  decide (args ++ copies.map (·.1)).Nodup && copies.all fun c => args.contains c.2

/-- `CallDesc.call` for code that returns a `ρ`. Rust's result is `value` of the
buffers' final contents and that `ρ`. At entry the first register of each of
`copies` holds what the second, an argument's, does. -/
def CallDesc.callWith (rust : Result α) (code : Code) (d : CallDesc β) (value : β → ρ → α)
    (copies : List (Fin 31 × Fin 31) := []) (_ : Linkable code d.statics = true := by dsimp only; decide +kernel)
    (_ : Copied d copies = true := by rfl) : Call α where
  rust := rust
  code := code
  entry s := Entry d code s ∧ ∀ c ∈ copies, s.cpu.x c.1 = s.cpu.x c.2
  frame s u := Frame d s.cpu u.cpu
  output s u r := ∃ b, d.Returned s.cpu u.cpu b ∧ r = value b (Returns.read (u.cpu.x 1 ++ u.cpu.x 0))

end rind.aarch64.aapcs64
