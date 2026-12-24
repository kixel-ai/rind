module

public import VerifiedGarbage.TCB.AArch64.Isa

/-!
# How a function calls a Keccak permutation

By its name (`bl`), or by the address its caller left in its frame (`callS`:
`ldr x16, [sp, #off]`, then `blr x16`, an indirect call of one function): a
generator that takes the form (`via`) makes either the code that calls one
implementation, or the code that is the same for every one.
-/

@[expose] public section

namespace VG.Impl.Sha3.AArch64

open VG.AArch64

/-- The call of `n`, whose code is `b`, by the address at `sp + off`. -/
def callS (off : Nat) (n : String) (b : Prog isa) : Prog isa :=
  .seq (.block [.ldrSp .x16 off]) (.icall (.blr .x16) n b (.block []))

/-- The call of `n`, whose code is `b`: by the address at `sp + off` if `via`. -/
def callAs (via : Bool) (off : Nat) (n : String) (b : Prog isa) : Prog isa :=
  match via with
  | false => .call n b
  | true => callS off n b

end VG.Impl.Sha3.AArch64
