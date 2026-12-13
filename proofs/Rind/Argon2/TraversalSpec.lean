module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2.Funs
@[expose] public section
open Aeneas Aeneas.Std Result

/-!
# What `traversal_spec` means

The predicates `Traversal.lean`'s top theorem, `traversal_spec`, is
stated in, kept apart from its proofs so an audit reads exactly what it
claims: which costs it starts from, and what holds of the memory after the
traversal. `Holds` reads the counters of `FunsExternal.lean`'s model of
`Argon2Memory`; `Legal` restates the limits `Params::new` enforces.
`SeedsFinish` states the outstanding totality condition on the extracted H′.
-/

namespace Rind.Argon2

open rind.argon2 rind.argon2.low.generic.argon2

/-- The memory has lanes of the geometry's length, each set as far as `set` says. -/
def Holds (geometry : mid.argon2.Geometry) (memory : Argon2Memory) (set : Nat → Nat) : Prop :=
  memory.lane_len = geometry.lane_len ∧ memory.set.length = geometry.lanes.val ∧
    ∀ other < geometry.lanes.val, (memory.set.getD other 0#usize).val = set other

/-- RFC 9106's limits on a cost, which `Params::new` checks: at least one
pass and one lane, fewer than 2^24 lanes, and at least 8 KiB per lane. -/
def Legal (params : high.argon2.Params) : Prop :=
  0 < params.passes.val ∧ 0 < params.lanes.val ∧ params.lanes.val < 2 ^ 24 ∧
    8 * params.lanes.val ≤ params.memory_kib.val

/-- The traversal only needs H′ to finish, independent of the resulting words. -/
def SeedsFinish (h0 : Std.Array U8 64#usize) : Prop :=
  ∀ column lane, ∃ block, mid.argon2.seed_block h0 column lane = ok block

end Rind.Argon2
