module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2.FunsExternal
public import Rind.Argon2.HashSpec
public import Rind.Argon2.Spec
@[expose] public section
open Aeneas Aeneas.Std Result

/-!
# Argon2id traversal and tag specifications

`Holds` reads the counters of the modeled `Argon2Memory`. `visible` retains
only initialized contents. `matrix` computes them independently of the Rust
loops and the memory wrapper, for any compression function.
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

/-- Keep a completed write behind a constructor. With a bare function,
Lean eta-expands each step and recomputes its dependencies on every read. -/
@[ext] structure Matrix where
  read : Nat → Nat → Argon2Block

/-- The projection forgets all uninitialized storage. -/
def visible (geometry : mid.argon2.Geometry) (memory : Argon2Memory) : Matrix := ⟨fun l c =>
  if l < geometry.lanes.val ∧ c < (memory.set.getD l 0#usize).val then memory.blocks l c
  else Std.Array.repeat 128#usize 0#u64⟩

abbrev Compression := Argon2Block → Argon2Block → Argon2Block

def asWord (n : Nat) : U64 := ⟨BitVec.ofNat 64 n⟩

/-- RFC 9106 §3.4.1.2 uses the rounded block count, unlike H₀. The
counter starts at one and supplies 128 address words at a time. -/
def addressInput (geometry : mid.argon2.Geometry) (pass slice lane counter : Nat) : Argon2Block :=
  Std.Array.make 128#usize ([asWord pass, asWord lane, asWord slice,
    asWord (geometry.lanes.val * geometry.lane_len.val), asWord geometry.passes.val,
    2#u64, asWord counter] ++ List.replicate 121 0#u64)

def addressBlock (compress : Compression) (geometry : mid.argon2.Geometry)
    (pass slice lane counter : Nat) :=
  let zero := Std.Array.repeat 128#usize 0#u64
  compress zero (compress zero (addressInput geometry pass slice lane counter))

def addressWord (compress : Compression) (geometry : mid.argon2.Geometry)
    (pass slice lane index : Nat) :=
  (addressBlock compress geometry pass slice lane (index / 128 + 1)).val[index % 128]!

/-- RFC 9106 §3.2 writes G on the first pass and xors it into the old
block on later passes. Only this position in the matrix changes. -/
def matrixStep (compress : Compression)
    (blocks : Nat → Nat → Argon2Block) (segment pass lane column refLane refColumn : Nat) : Matrix :=
  let out := compress (blocks lane (previousColumn segment column)) (blocks refLane refColumn)
  let value := if pass = 0 then out else low.argon2Xor (blocks lane column) out
  ⟨fun l c => if l = lane ∧ c = column then value else blocks l c⟩

/-- RFC 9106 §3.4.1 uses the independent stream only in the first half
of pass zero. Later addresses come from the preceding block itself. -/
def randomWord (compress : Compression) (geometry : mid.argon2.Geometry)
    (pass slice lane index : Nat) (blocks : Matrix) : U64 :=
  if pass = 0 ∧ slice < 2 then addressWord compress geometry pass slice lane index
  else (blocks.read lane (previousColumn geometry.segment_len.val
    (slice * geometry.segment_len.val + index))).val[0]!

def fillPosition (compress : Compression) (geometry : mid.argon2.Geometry)
    (pass slice index : Nat) (blocks : Matrix) (lane : Nat) : Matrix :=
  let word := (randomWord compress geometry pass slice lane index blocks).val
  let segment := geometry.segment_len.val
  let lanes := geometry.lanes.val
  let l := referenceLane lanes pass slice lane word
  let c := (referenceStart segment pass slice +
    referenceRank lanes segment pass slice lane index word) % (4 * segment)
  matrixStep compress blocks.read segment pass lane (slice * segment + index) l c

/-- Fold over the half-open interval [start, stop). -/
def visit (step : Matrix → Nat → Matrix) (start stop : Nat) (blocks : Matrix) :=
  (List.range' start (stop - start)).foldl step blocks

def fillIndex (compress : Compression) (geometry : mid.argon2.Geometry)
    (pass slice group stop : Nat) (blocks : Matrix) (index : Nat) : Matrix :=
  visit (fillPosition compress geometry pass slice index) group stop blocks

def fillGroup (compress : Compression) (geometry : mid.argon2.Geometry)
    (pass slice group stop : Nat) :=
  visit (fillIndex compress geometry pass slice group stop)
    (firstIndex pass slice) geometry.segment_len.val

/-- A legal serial order within the slice, taking up to four lanes at a
time. No lane can reference another lane's current segment. -/
def groups (compress : Compression) (geometry : mid.argon2.Geometry)
    (pass slice group : Nat) (blocks : Matrix) : Matrix :=
  if group < geometry.lanes.val then
    let stop := min (group + 4) geometry.lanes.val
    groups compress geometry pass slice stop (fillGroup compress geometry pass slice group stop blocks)
  else blocks
termination_by geometry.lanes.val - group
decreasing_by omega

def fillSlice (compress : Compression) (geometry : mid.argon2.Geometry)
    (pass : Nat) (blocks : Matrix) (slice : Nat) : Matrix :=
  groups compress geometry pass slice 0 blocks

def fillPass (compress : Compression) (geometry : mid.argon2.Geometry)
    (blocks : Matrix) (pass : Nat) : Matrix :=
  visit (fillSlice compress geometry pass) 0 4 blocks

def initialMatrix (geometry : mid.argon2.Geometry) (h0 : List U8) : Matrix := ⟨fun l c =>
  if l < geometry.lanes.val ∧ c < 2 then seed h0 c l else Std.Array.repeat 128#usize 0#u64⟩

def matrix (compress : Compression) (geometry : mid.argon2.Geometry) (h0 : List U8) : Matrix :=
  visit (fillPass compress geometry) 0 geometry.passes.val (initialMatrix geometry h0)

/-- RFC 9106's limits on a cost, which `Params::new` checks: at least one
pass and one lane, fewer than 2^24 lanes, and at least 8 KiB per lane. -/
def Legal (params : high.argon2.Params) : Prop :=
  0 < params.passes.val ∧ 0 < params.lanes.val ∧ params.lanes.val < 2 ^ 24 ∧
    8 * params.lanes.val ≤ params.memory_kib.val

/-- RFC 9106 §3.2 xors the last column of all lanes before applying H′. -/
def finalBlock (blocks : Matrix) (lanes laneLen : Nat) :=
  (List.range lanes).foldl (fun acc lane => low.argon2Xor acc (blocks.read lane (laneLen - 1)))
    (Std.Array.repeat 128#usize 0#u64)

def blockBytes (b : Argon2Block) : List U8 :=
  b.val.flatMap fun w => w.bv.toLEBytes.map (@UScalar.mk .U8)

/-- The rounded geometry calculated directly from the requested cost. -/
def layout (params : high.argon2.Params) : mid.argon2.Geometry :=
  let segment := segmentLength params.memory_kib.val params.lanes.val
  ⟨params.lanes, asWord (reciprocal params.lanes.val), params.passes,
    ⟨BitVec.ofNat _ segment⟩, ⟨BitVec.ofNat _ (4 * segment)⟩⟩

/-- RFC 9106 §3.2 from the requested cost through the rounded matrix,
last-column xor and H′. The compressor is a parameter for SIMD refinement. -/
def tag (compress : Compression) (params : high.argon2.Params)
    (password salt secret data : List U8) (n : Nat) : List U8 :=
  let geometry := layout params
  let h0 := initialHash params.lanes.val n params.memory_kib.val params.passes.val password salt secret data
  let filled := matrix compress geometry h0
  longHash n (blockBytes (finalBlock filled geometry.lanes.val geometry.lane_len.val))

end Rind.Argon2
