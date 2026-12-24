module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Slice
public import Rind.Argon2.Funs
@[expose] public section
open Aeneas Aeneas.Std Result

namespace rind.argon2

/-- The two assembly contracts used by the shared ct_equal proof. Each
target supplies them from its own assembly bindings. The byte comparison's
length must fit armv7's 32-bit argument register. `Secret::verify` compares
only tags its length check bounds by it, so no caller assumes the bound. -/
class Comparisons (target : outParam Target) [Backend target] : Prop where
  fixed (a b : Std.Array U8 16#usize) :
    low.cpu.ct_compare_16 a b ⦃ r => (r.val = 0 ↔ a.val = b.val) ⦄
  bytes (a b : Slice U8) (hn : min a.length b.length < 2 ^ 32) :
    low.cpu.ct_compare_bytes a b ⦃ r =>
      (r.val = 0 ↔ a.val.take (min a.length b.length) = b.val.take (min a.length b.length)) ⦄

attribute [step] Comparisons.fixed Comparisons.bytes

end rind.argon2
