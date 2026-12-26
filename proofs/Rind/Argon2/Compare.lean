module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Slice
public import Rind.Argon2.Funs
@[expose] public section
open Aeneas Aeneas.Std Result

namespace rind.argon2

/-- The 16-byte compare's assembly contract, used by the shared ct_equal
proof. Both targets supply it from their own assembly bindings. -/
class Comparisons (target : outParam Target) [Backend target] : Prop where
  fixed (a b : Std.Array U8 16#usize) :
    low.cpu.ct_compare_16 a b ⦃ r => (r.val = 0 ↔ a.val = b.val) ⦄

attribute [step] Comparisons.fixed

end rind.argon2
