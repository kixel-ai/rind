module

public import VerifiedGarbage.Impl.StackScratch.AArch64

/-!
# A pointer argument on the stack (AArch64)

`withPtrArg bytes m r off c` runs `c`, a function with one more argument than
its caller passes, after its `m` stack arguments (its eight argument
registers all taken): the address `r + off`, into a buffer the caller passed
(AES-GCM's powers, in its prepared key context). It allocates a frame of
`bytes` bytes and lays out in it what `c` expects to find at and above `sp`
on entry (the return address is in `x30`, not on the stack): a copy of the
`m` stack arguments, then the address. It passes them through `x16` (the
frame's base) and `x17`, which no argument is in. `bytes` is a multiple of
16, so `sp` stays 16-byte aligned.
-/

@[expose] public section

namespace VG.Impl.StackScratch.AArch64

open VG.AArch64

/-- Copy the `m` stack arguments to the frame's base (in `x16`), and pass
`r + off` as the next one. -/
def setPtrArgs (bytes m : Nat) (r : Reg) (off : Nat) : List Instr :=
  .addSp .x16 0 :: (List.range m).flatMap (copyArg bytes) ++
    [.addImm .x .x17 r off, .str .x .x17 .x16 (8 * m)]

/-- `c`, which takes the address `r + off` on the stack after `m` other stack
arguments, in a frame of `bytes` bytes on the stack that holds them. -/
def withPtrArg (bytes m : Nat) (r : Reg) (off : Nat) (c : Prog isa) : Prog isa :=
  .frame (.alloc bytes) (.seq (.block (setPtrArgs bytes m r off)) c) (.free bytes)

end VG.Impl.StackScratch.AArch64
