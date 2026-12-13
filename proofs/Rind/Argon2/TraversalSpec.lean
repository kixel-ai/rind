module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2.Funs
public import Rind.Argon2.HashSpec
public import Rind.Argon2.Memory
@[expose] public section
open Aeneas Aeneas.Std Result

/-!
# Argon2id traversal and tag specifications

`Holds` reads the counters of the modeled `Argon2Memory`. `Seeded` and
`matrixStep` describe block contents during seeding and at a single write.
`Tag` relates the derived bytes to the result of the extracted traversal.
-/

namespace Rind.Argon2

open rind.argon2 rind.argon2.low.generic.argon2

/-- The memory has lanes of the geometry's length, each set as far as `set` says. -/
def Holds (geometry : mid.argon2.Geometry) (memory : Argon2Memory) (set : Nat → Nat) : Prop :=
  memory.lane_len = geometry.lane_len ∧ memory.set.length = geometry.lanes.val ∧
    ∀ other < geometry.lanes.val, (memory.set.getD other 0#usize).val = set other

/-- During seeding, every initialized block holds its own lane and column's H′. -/
def Seeded (geometry : mid.argon2.Geometry) (memory : Argon2Memory) (h0 : List U8)
    (set : Nat → Nat) : Prop :=
  Holds geometry memory set ∧ ∀ l < geometry.lanes.val, ∀ c < set l,
    memory.blocks l c = seed h0 c l

/-- RFC 9106 §3.2 writes G on the first pass and xors it into the old
block on later passes. Only this position in the matrix changes. -/
def matrixStep (compress : Argon2Block → Argon2Block → Argon2Block)
    (blocks : Nat → Nat → Argon2Block) (segment pass lane column refLane refColumn : Nat) :=
  let out := compress (blocks lane (previousColumn segment column)) (blocks refLane refColumn)
  fun l c => if l = lane ∧ c = column then
    if pass = 0 then out else low.argon2Xor (blocks lane column) out
  else blocks l c

/-- RFC 9106's limits on a cost, which `Params::new` checks: at least one
pass and one lane, fewer than 2^24 lanes, and at least 8 KiB per lane. -/
def Legal (params : high.argon2.Params) : Prop :=
  0 < params.passes.val ∧ 0 < params.lanes.val ∧ params.lanes.val < 2 ^ 24 ∧
    8 * params.lanes.val ≤ params.memory_kib.val

/-- RFC 9106 §3.2 xors the last column of all lanes before applying H′. -/
def finalBlock (blocks : Nat → Nat → Argon2Block) (lanes laneLen : Nat) :=
  (List.range lanes).foldl (fun acc lane => low.argon2Xor acc (blocks lane (laneLen - 1)))
    (Std.Array.repeat 128#usize 0#u64)

def blockBytes (b : Argon2Block) : List U8 :=
  b.val.flatMap fun w => w.bv.toLEBytes.map (@UScalar.mk .U8)

/-- The remaining boundary is the contents computed by the extracted
matrix fill. The initial hash, final xor and variable-length hash are
specified independently of Rust. -/
def Tag (cost : mid.argon2.Cost) (geometry : mid.argon2.Geometry) (g : low.Argon2Kernel)
    (memory : Argon2Memory) (password salt secret data : List U8) (n : Nat) (tag : List U8) : Prop :=
  ∃ (h0 : Std.Array U8 64#usize) (filled : Argon2Memory),
    h0.val = initialHash cost.lanes.val n cost.memory_kib.val cost.passes.val password salt secret data ∧
    geometry.lanes = cost.lanes ∧ geometry.passes = cost.passes ∧
    geometry.segment_len.val = segmentLength cost.memory_kib.val cost.lanes.val ∧
    geometry.lane_len.val = 4 * geometry.segment_len.val ∧
    geometry.fill g memory h0 = ok filled ∧ Holds geometry filled (fun _ => geometry.lane_len.val) ∧
    tag = longHash n (blockBytes (finalBlock filled.blocks geometry.lanes.val geometry.lane_len.val))

end Rind.Argon2
