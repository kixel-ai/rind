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

end Rind.AArch64.Compare
