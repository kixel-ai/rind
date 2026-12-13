module
import ArmPilot.Forward
import ArmPilot.Generated.Execute

namespace ArmPilot

-- X1 is a base, X0 is zero. A load from X1+8 is deliberately unaligned.
private def sample : Machine := {
  x := fun i => if i = 1 then 17 else if i = 31 then 9 else 0
  sp := 16, pc := 64, nzcv := 3, dit := true, vl := .b256
  z := fun _ => 0
  mem := fun addr => addr.setWidth 8
}

private def observe (w : BitVec 32) := do
  let s ← step execute w sample
  return (s.x 0, s.pc, s.trace)

-- LDR X0, [X1, #8]. Reject the STR opcode. Exchanging the two operands
-- is still a valid LDR, but X0 is untouched and the address changes.
example : observe 0xf9400420 = some (0x201f1e1d1c1b1a19, 68, [25]) := by decide +kernel
example : observe 0xf9000420 = none := by decide +kernel
example : observe 0xf9400401 = some (0, 68, [8]) := by decide +kernel

-- CMP X1, X2 discards the result. SUBS X0, X1, XZR reads zero.
-- Poison slot 31 so a read from or write to the backing array is visible.
private def compareThenSubtract := do
  let a ← step execute 0xeb02003f sample
  let b ← step execute 0xeb1f0020 a
  return (a.x 31, b.x 0)

example : compareThenSubtract = some (9, 17) := by decide +kernel

-- LDR X0, [SP]. SA0 checks the SP before computing the address.
example : (step execute 0xf94003e0 { sample with sp := 8 }).isNone := by decide +kernel
example : observe 0xf94003e0 = some (0x1716151413121110, 68, [16]) := by decide +kernel

end ArmPilot
