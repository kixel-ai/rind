-- Written for Graviola by Joe Birr-Pixton, 2024.
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

module
public import RindIsa.AArch64
@[expose] public section

namespace Rind.AArch64.Compare
open VG

/-- The two halves of each block arrive in x0:x1 and x2:x3. -/
def fixed : Prog isa := .block [
  .vg (.logic .eor .x .x0 .x0 .x2), .vg (.logic .eor .x .x1 .x1 .x3),
  .vg (.logic .orr .x .x0 .x0 .x1)]

/-- One byte from each slice, folded into the low byte of x3. -/
def step : Prog isa := .block [
  .vg (.ldrb .x4 .x0 0), .vg (.ldrb .x5 .x1 0),
  .vg (.logic .eor .w .x4 .x4 .x5), .vg (.logic .orr .w .x3 .x3 .x4),
  .vg (.addImm .x .x0 .x0 1), .vg (.addImm .x .x1 .x1 1), .vg (.subImm .x .x2 .x2 1)]

/-- The loop's entry and tail share the same CMP in the emitted block. -/
def bytes : Prog isa :=
  let test : Prog isa := .block [.cmpImm .x2 0]
  .seq test (.ite (.flags .eq) (.block []) (.loop (.seq step test) (.flags .ne)))

end Rind.AArch64.Compare
