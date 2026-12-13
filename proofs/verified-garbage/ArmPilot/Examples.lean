module
import ArmPilot.Forward
import ArmPilot.Generated.Execute

namespace ArmPilot

-- X1 is a base, X0 is zero. A load from X1+8 is deliberately unaligned.
private def sample : Machine := {
  x := fun i => if i = 1 then 17 else 0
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

end ArmPilot
