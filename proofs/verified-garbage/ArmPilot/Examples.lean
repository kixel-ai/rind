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

-- LDR X0, [X1, #8]. Exchanging the two operands
-- is still a valid LDR, but X0 is untouched and the address changes.
example : observe 0xf9400420 = some (0x201f1e1d1c1b1a19, 68, [25]) := by decide +kernel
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


-- Only the store overwrites bytes 25 through 32, without changing X0.
private def memory (w : BitVec 32) := do
  let s ← step execute w sample
  return (s.x 0, [s.mem 24, s.mem 25, s.mem 32, s.mem 33], s.trace)

example : memory 0xf9000420 = some (0, [24, 0, 0, 33], [25]) := by decide +kernel
example : memory 0xf9400420 ≠ memory 0xf9000420 := by decide +kernel
example : observe 0xf9400820 ≠ observe 0xf9400420 := by decide +kernel

-- Push X1, then pop into X29. Pre-index and post-index both access zero.
private def stack := do
  let a ← step execute 0xf81f0fe1 sample
  let b ← step execute 0xf84107fd a
  return ([a.sp, b.x 29, b.sp, b.pc], a.mem 8, b.trace)

example : stack = some ([0, 17, 16, 72], 8, [0, 0]) := by decide +kernel
example : (step execute 0xf8410421 sample).isNone := by decide +kernel

-- CMP X1, #17 sets Z and C. Reverse the branch or change the displacement.
private def compareBranch (w : BitVec 32) := do
  let a ← step execute 0xf100443f sample
  let b ← step execute w a
  return (b.nzcv, b.pc, b.trace)

example : compareBranch 0x54ffffe0 = some (6, 64, []) := by decide +kernel
example : compareBranch 0x54ffffe1 = some (6, 72, []) := by decide +kernel
example : compareBranch 0x54000040 = some (6, 76, []) := by decide +kernel
example : observe 0x17ffffff = some (0, 60, []) := by decide +kernel
example : observe 0x97ffffff = none := by decide +kernel

private def pair := accesses (.ld2Post .s4 .v0 .x0)
example : pair [8, 24] = [8, 12, 16, 20, 24, 28, 32, 36] := by decide +kernel
example : pair [24, 8] ≠ pair [8, 24] := by decide +kernel
example : pair [8] ≠ pair [8, 24] := by decide +kernel

end ArmPilot
