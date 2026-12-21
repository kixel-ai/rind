module
import ArmPilot.Symbol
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

-- CSET CS and CSETM CC read XZR, even with a poisoned backing slot.
-- Inverting the encoded condition swaps the two outcomes.
example : observe 0x9a9f37e0 = some (1, 68, []) := by decide +kernel
example : observe 0x9a9f27e0 = some (0, 68, []) := by decide +kernel
example : observe 0xda9f23e0 = some (0, 68, []) := by decide +kernel
example : observe 0xda9f33e0 = some (~~~0, 68, []) := by decide +kernel

-- ORR X0, XZR, #0x8000000000000001 and MOVN X0, #0x1234.
-- Reject all-ones imms and a 32-bit MOVN with a 32-bit shift.
example : observe 0xb24107e0 = some (0x8000000000000001, 68, []) := by decide +kernel
example : observe 0xb241ffe0 = none := by decide +kernel
example : observe 0x92824680 = some (0xffffffffffffedcb, 68, []) := by decide +kernel
example : observe 0x12c24680 = none := by decide +kernel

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
-- B and BL reach the same target, but only BL changes the link.
-- BLR X30 must use the original X30 as the destination.
private def link (w : BitVec 32) := do
  let a ← step execute w (sample.writeX 30 8192)
  return (a.pc, a.x 30, a.trace)

example : link 0x17ffffff = some (60, 8192, []) := by decide +kernel
example : link 0x97ffffff = some (60, 68, []) := by decide +kernel
example : link 0xd63f03c0 = some (8192, 68, []) := by decide +kernel
example : link 0xd65f03c0 = some (8192, 8192, []) := by decide +kernel
example : observe 0xd503201f = some (0, 68, []) := by decide +kernel
example : observe 0xd503203f = none := by decide +kernel

-- CCMP X1, #17, #9 with NE and EQ. Only NE computes flags here.
example : (step execute 0xfa511829 sample).map (·.nzcv) = some 6 := by decide +kernel
example : (step execute 0xfa510829 sample).map (·.nzcv) = some 9 := by decide +kernel
-- UMULH reserves Ra = 31.
example : observe 0x9bc27c20 = some (0, 68, []) := by decide +kernel
example : observe 0x9bc27820 = none := by decide +kernel

-- Read before writeback. Reject either overlapping base and destination.
private def bytes := do
  let a ← step execute 0x385ffc20 sample
  let b ← step execute 0x38001420 a
  return (a.x 0, a.x 1, b.x 1, b.trace)

example : bytes = some (16, 16, 17, [16, 16]) := by decide +kernel
example : observe 0x385ffc21 = none := by decide +kernel
example : observe 0x38001421 = none := by decide +kernel

-- Q2 receives bytes 17..32. UMOV reads its last byte or last word.
-- Reversing the EXT sources moves byte 32 out of the low position.
private def lanesAfterLoad (w : BitVec 32) := do
  let a ← step execute 0x3cc10422 sample
  let b ← step execute w a
  let c ← step execute 0x3c810422 b
  return ([(b.x 0).toNat, ((b.z 0).setWidth 16).toNat, (c.x 1).toNat, (c.mem 33).toNat, (c.mem 48).toNat], c.trace)

example : lanesAfterLoad 0x0e1f3c40 = some ([32, 0, 49, 17, 32], [17, 33]) := by decide +kernel
example : lanesAfterLoad 0x0e1c3c40 = some ([0x201f1e1d, 0, 49, 17, 32], [17, 33]) := by decide +kernel
example : lanesAfterLoad 0x6e037840 = some ([0, 32, 49, 17, 32], [17, 33]) := by decide +kernel
example : lanesAfterLoad 0x6e027860 = some ([0, 0x1100, 49, 17, 32], [17, 33]) := by decide +kernel

-- From the end of page 3, ADRP -1 page then ADD #0x123. Mutate each
-- relocation independently. ADD executes on the following page.
private def address (hi lo : BitVec 32) := do
  let a ← step execute hi { sample with pc := 0x3ffc }
  let b ← step execute lo a
  return (a.x 0, b.x 0, b.pc, b.trace)

example : address 0xf0ffffe0 0x91048c00 = some (0x2000, 0x2123, 0x4004, []) := by decide +kernel
example : address 0x90000000 0x91048c00 ≠ address 0xf0ffffe0 0x91048c00 := by decide +kernel
example : address 0xf0ffffe0 0x91049000 ≠ address 0xf0ffffe0 0x91048c00 := by decide +kernel

-- S = 0x2ff0 and A = 0x34 carry into the ADRP page. Using the page
-- of S alone or the low field of S alone gives the wrong address.
example : address (adrpWord .x0 ((delta 0x3ffc (0x2ff0+0x34)).setWidth 21))
    (loWord .x0 ((0x2ff0+0x34 : VG.Addr).setWidth 12)) = some (0x3000, 0x3024, 0x4004, []) := by
  decide +kernel
example : address 0xf0ffffe0 0x91009000 = some (0x2000, 0x2024, 0x4004, []) := by decide +kernel
example : address 0x90000000 0x913fc000 = some (0x3000, 0x3ff0, 0x4004, []) := by decide +kernel

-- lld's relaxation of the same S+A: NOP, then ADR at 0x4000 back 0xfdc
-- bytes. Bit 2 of that offset is set, so leaking it into bit 31 would
-- decode as ADRP. Setting the op bit or rotating immlo moves the target.
example : address 0xd503201f (adrWord .x0 ((0x2ff0 + 0x34 - 0x4000 : VG.Addr).setWidth 21)) =
    some (0, 0x3024, 0x4004, []) := by decide +kernel
example : address 0xd503201f 0x10ff8120 = some (0, 0x3024, 0x4004, []) := by decide +kernel
example : address 0xd503201f 0x90ff8120 ≠ address 0xd503201f 0x10ff8120 := by decide +kernel
example : address 0xd503201f 0x30ff8120 ≠ address 0xd503201f 0x10ff8120 := by decide +kernel

-- EOR X0, X1, #0x30. The all-ones immediate is reserved. TST
-- selects either bit 4 or bit 5, discarding the result and clearing C,V.
example : observe 0xd27c0420 = some (33, 68, []) := by decide +kernel
example : observe 0xd27cfc20 = none := by decide +kernel
example : (step execute 0xf27c003f sample).map (·.nzcv) = some 0 := by decide +kernel
example : (step execute 0xf27b003f sample).map (·.nzcv) = some 4 := by decide +kernel

-- LDRB W0, [X1, X1]. An invalid extension option rejects the word.
example : observe 0x38616820 = some (34, 68, [34]) := by decide +kernel
example : observe 0x38612820 = none := by decide +kernel

private def pair := accesses (.ld2Post .s4 .v0 .x0)
example : pair [8, 24] = [8, 12, 16, 20, 24, 28, 32, 36] := by decide +kernel
example : pair [24, 8] ≠ pair [8, 24] := by decide +kernel
example : pair [8] ≠ pair [8, 24] := by decide +kernel

-- LDP X0, X2, [X1], #16. Reject overlapping load destinations
-- and writeback to either target, but allow a store from one register twice.
private def postPair (w : BitVec 32) := do
  let a ← step execute w sample
  return (a.x 0, a.x 2, a.x 1, a.trace)

example : postPair 0x28c10820 = some (0x14131211, 0x18171615, 25, [17, 21]) := by decide +kernel
example : postPair 0x28c10020 = none := by decide +kernel
example : postPair 0x28c10821 = none := by decide +kernel
example : postPair 0x28c10420 = none := by decide +kernel
example : observe 0xb8404421 = none := by decide +kernel
-- Only the SP base requires alignment. The frame pointer itself may be unaligned.
example : (step execute 0xa9400be0 { sample with sp := 8 }).isNone := by decide +kernel
example : (step execute 0xa9400ba0 { sample.writeX 29 9 with sp := 8 }).map (·.trace) =
    some [9, 17] := by decide +kernel

example : postPair 0xa8c10820 = some (0x1817161514131211, 0x201f1e1d1c1b1a19, 33, [17, 25]) := by decide +kernel
example : postPair 0xa8c10020 = none := by decide +kernel
example : postPair 0xa8c10821 = none := by decide +kernel
example : postPair 0xa8c10420 = none := by decide +kernel
example : (step execute 0xa9000421 sample).map (·.trace) = some [17, 25] := by decide +kernel
example : (step execute 0xa9bf7bfd { sample with sp := 8 }).isNone := by decide +kernel
example : observe 0x6d4003e0 = none := by decide +kernel
example : observe 0xad400020 = none := by decide +kernel
example : observe 0xad7f8820 = some (0, 68, [1, 17]) := by decide +kernel

-- LD2 .4S starts at V31, wrapping to V0. LD1 of two registers
-- visits the same eight words in memory, but distributes them differently.
private def structureLoad (w : BitVec 32) := do
  let a ← step execute w sample
  return ([(a.z 31).extractLsb' 32 8, (a.z 0).setWidth 8, (a.z 0).extractLsb' 96 8],
    a.x 1, a.trace)

example : structureLoad 0x4cdf883f = some ([25, 21, 45], 49, [17, 21, 25, 29, 33, 37, 41, 45]) := by decide +kernel
example : structureLoad 0x4cdfa83f = some ([21, 33, 45], 49, [17, 21, 25, 29, 33, 37, 41, 45]) := by decide +kernel
example : structureLoad 0x4dffe83f = some ([17, 21, 21], 33, [17, 21, 25, 29]) := by decide +kernel
example : structureLoad 0x4d60e83f = some ([17, 21, 21], 17, [17, 21, 25, 29]) := by decide +kernel
example : structureLoad 0x4cdf183f = none := by decide +kernel

private def roundTrip := do
  let a ← step execute 0x0cdf7c3f sample
  let b ← step execute 0x0c9f703f a
  return ([b.mem 24, b.mem 25, b.mem 32, b.mem 33], b.x 1, b.trace)

example : roundTrip = some ([24, 17, 24, 33], 33, [17, 25, 26, 27, 28, 29, 30, 31, 32]) := by decide +kernel

-- With V1 = 1 and V0 = 0, SHA1H rotates the low word right by two.
-- Changing the opcode to SHA256SU0 or SHA512SU0 instead updates the high lane.
private def schedule (w : BitVec 32) := do
  let a ← step execute w { sample with z := fun i => if i = 1 then 1 else 0 }
  return (a.z 0, a.pc, a.trace)

example : schedule 0x5e280820 = some (0x40000000, 68, []) := by decide +kernel
example : schedule 0x5e282820 = some (0x02004000000000000000000000000000, 68, []) := by decide +kernel
example : schedule 0xcec08020 = some (0x81000000000000000000000000000000, 68, []) := by decide +kernel
example : schedule 0x5e280801 ≠ schedule 0x5e280820 := by decide +kernel

-- AND immediate and both edges of UBFM. An all-ones logical immediate
-- and a 32-bit shift with immr[5] set are unallocated.
example : observe 0x92400c20 = some (1, 68, []) := by decide +kernel
example : observe 0x9240fc20 = none := by decide +kernel
example : observe 0x53010020 = some (0x80000000, 68, []) := by decide +kernel
example : observe 0x53210020 = none := by decide +kernel
example : observe 0xd37ffc20 = some (0, 68, []) := by decide +kernel

-- A zero immh selects the modified-immediate class. Check MOVI as
-- well as SHL and USHR at the limits of their byte shifts.
example : schedule 0x4f04e620 = some (0x91919191919191919191919191919191, 68, []) := by decide +kernel
example : schedule 0x4f0f5420 = some (128, 68, []) := by decide +kernel
example : schedule 0x6f080420 = some (0, 68, []) := by decide +kernel
example : schedule 0x6e200820 = some (0x1000000, 68, []) := by decide +kernel
example : schedule 0x4e286820 = some (0x03010102, 68, []) := by decide +kernel

private def vectors (w : BitVec 32) (x y : BitVec 128) := do
  let s ← step execute w { sample with z := fun i =>
    (if i = 1 then x else if i = 2 then y else if i = 0 then 0xbbaa else 0).setWidth 2048 }
  return (s.z 0, s.pc, s.trace)

-- ZIP1, carryless multiplication, and the upper-half byte form.
example : vectors 0x4e023820 0x1234 0x5678 = some (0x56127834, 68, []) := by decide +kernel
example : vectors 0x0ee2e020 3 3 = some (5, 68, []) := by decide +kernel
example : vectors 0x4e22e020 (3 <<< 64) (3 <<< 64) = some (5, 68, []) := by decide +kernel

-- Table two wraps from V31 to V0. Only TBX retains the old byte for index 32.
example : vectors 0x4e0223e0 0 0x2010 = some (0xaa, 68, []) := by decide +kernel
example : vectors 0x4e0233e0 0 0x2010 = some (0xbbaa, 68, []) := by decide +kernel

-- The partial projection rejects saturation, including a by-element
-- multiply selecting the very last halfword.
example : vectors 0x4ea2b420 0x80000000 0x80000000 = none := by decide +kernel
example : vectors 0x4ea2b420 0x80000000 0x80000001 = some (0x7fffffff, 68, []) := by decide +kernel
example : vectors 0x4f72d820 0x8000 (0x8000 <<< 112) = none := by decide +kernel

-- bn_mul_mont forms. TST X1, #0xf and TST XZR, #0xf clear C and V; XZR
-- ignores the poisoned slot. An all-ones imms is unallocated.
example : (step execute 0xf2400c3f sample).map (·.nzcv) = some 0 := by decide +kernel
example : (step execute 0xf2400fff sample).map (·.nzcv) = some 4 := by decide +kernel
example : (step execute 0xf240fc3f sample).isNone := by decide +kernel
-- MOV SP, X1 and SUB SP, X1, #2 write SP, not the poisoned slot.
example : (step execute 0x9100003f sample).map (fun a => (a.sp, a.x 31)) = some (17, 9) := by decide +kernel
example : (step execute 0xd100083f sample).map (·.sp) = some 15 := by decide +kernel
-- CMP X1, X29 against X29 = 0, then X29 = X1.
example : (step execute 0xeb1d003f sample).map (·.nzcv) = some 2 := by decide +kernel
example : (step execute 0xeb1d003f (sample.writeX 29 17)).map (·.nzcv) = some 6 := by decide +kernel
-- ADCS X0, XZR, X1 adds the carry. EXTR X0, XZR, X1, #4 needs N = sf.
example : observe 0xba0103e0 = some (18, 68, []) := by decide +kernel
example : observe 0x93c113e0 = some (1, 68, []) := by decide +kernel
example : observe 0x938113e0 = none := by decide +kernel
example : (step execute 0xaa1f03e1 sample).map (·.x 1) = some 0 := by decide +kernel
-- LDR X0, [X1], #8 writes back after the load. Rt = Rn is rejected.
example : postPair 0xf8408420 = some (0x1817161514131211, 0, 25, [17]) := by decide +kernel
example : observe 0xf8408421 = none := by decide +kernel

private def fpFrame (w : BitVec 32) (sp : BitVec 64) := do
  let a ← step execute w { sample with sp }
  return (a.x 29, a.sp, a.trace)

-- LDR X29, [SP], #32 and STP X29, X30, [SP, #-32]! check SP alignment first.
example : fpFrame 0xf84207fd 16 = some (0x1716151413121110, 48, [16]) := by decide +kernel
example : fpFrame 0xf84207fd 8 = none := by decide +kernel
example : fpFrame 0xa9be7bfd 16 = some (0, -16, [-16, -8]) := by decide +kernel
example : fpFrame 0xa9be7bfd 8 = none := by decide +kernel
-- STP X0, X1, [X1, #-8] and STP XZR, XZR, [X1, #8]. Only an SP base checks alignment.
example : memory 0xa93f8420 = some (0, [0, 25, 32, 33], [9, 17]) := by decide +kernel
example : memory 0xa900fc3f = some (0, [24, 0, 0, 0], [25, 33]) := by decide +kernel
example : (step execute 0xa9007fff { sample with sp := 8 }).isNone := by decide +kernel

-- GNU as boundary encodings. Both SP loads use the last scaled offset.
example : observe 0x4b0103e0 = some (0xffffffef, 68, []) := by decide +kernel
example : observe 0x397fffe0 = some (15, 68, [4111]) := by decide +kernel
example : vectors 0xbd7fffe0 0 0 = some (0x0f0e0d0c, 68, [16396]) := by decide +kernel
example : observe 0xad1f8020 = some (0, 68, [1025, 1041]) := by decide +kernel
example : observe 0x53041020 = some (1, 68, []) := by decide +kernel
example : observe 0x12007820 = some (17, 68, []) := by decide +kernel
example : observe 0x12007c20 = none := by decide +kernel

-- LD1 into the last lane preserves the low lanes. STR scales X1 by 16.
example : vectors 0x4d409020 0 0 = some ((0x14131211#2048 <<< 96) + 0xbbaa, 68, [17]) := by decide +kernel
example : observe 0x3ca17820 = some (0, 68, [289]) := by decide +kernel
-- A borrow fills the narrowed lane. SUBHN2 preserves the lower half.
example : vectors 0x0e626020 0 1 = some (0xffff, 68, []) := by decide +kernel
example : vectors 0x4e626020 0 1 = some ((0xffff#2048 <<< 64) + 0xbbaa, 68, []) := by decide +kernel

end ArmPilot
