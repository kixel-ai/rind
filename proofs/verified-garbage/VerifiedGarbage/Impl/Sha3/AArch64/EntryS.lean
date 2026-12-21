module

public import VerifiedGarbage.Impl.Sha3.AArch64.ViaD8
public import VerifiedGarbage.Impl.Sha3.AArch64.CallForm

/-!
# Calling a function with addresses in the frame

A function that is the same code for every implementation of the functions
it calls, and whose callees need every callee-saved register for
themselves, calls them by their addresses (`callS`), which its caller leaves
in the bottom of its frame: at `sp`, `sp + 8`, … on entry. `entryS S R name
body` is the function that calls such a function, `name`, whose code is
`body`, with the addresses of `S` in its frame and, as `entryDS` does, those of
`R` in the registers it pairs them with.
-/

@[expose] public section

namespace VG.Impl.Sha3.AArch64

open VG.AArch64

/-- Put the addresses of the functions `S` lists at `sp + 8 * i`, …. -/
def putAddrs : Nat → List String → List Instr
  | _, [] => []
  | i, m :: S => [.adrSym .x16 m, .strSp .x16 (8 * i)] ++ putAddrs (i + 1) S

/-- Save the return address, then each register `R` lists, putting in it the
address of the function `R` pairs it with, above the addresses of the
functions `S` lists, at the bottom of the frame. -/
def enterS (S : List String) (R : List (String × VReg)) : List Instr :=
  .strSp .x30 (saveOff S.length) :: (saveRegs (saveOff S.length) 0 R ++ putAddrs 0 S)

/-- A call of `name`, whose code is `body`, with the address of each function
`R` lists in the register it pairs it with, and those of the functions `S`
lists at the bottom of its frame. -/
def entryS (S : List String) (R : List (String × VReg)) (name : String) (body : Prog isa) : Prog isa :=
  .frame (.alloc (frameDS S.length R.length))
    (.seq (.block (enterS S R)) (.seq (.call name body) (.block (leaveDS R S.length))))
    (.free (frameDS S.length R.length))

end VG.Impl.Sha3.AArch64
