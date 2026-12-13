module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Core
public import Rind.Argon2.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-!
# Argon2's memory, kernel and CPU boundaries

Hand models of the Rust Aeneas cannot translate, below, for the traversal
the translation runs. The memory's `MaybeUninit` reservations and raw-pointer
reads become a count of set blocks per lane and a function from lane and
column to contents. Each assertion fails the model as it panics the Rust, so
a traversal that succeeds met every assertion `compress`, `block`, and `push`
make. `prefetch` only hints at a read, so it is a no-op. The compression G
is assumed total and its value is opaque. The traversal uses the extracted
seed hash with an explicit success hypothesis. `admin/prove` checks the
memory and dispatch quote against the source.

```rust
impl Argon2Kernel {
    /// G(`x`, `y`).
    pub(crate) fn g(self, x: &Argon2Block, y: &Argon2Block) -> Argon2Block {
        let mut out = MaybeUninit::uninit();
        self.compress(x, y, Argon2Out::Set(&mut out));
        // SAFETY: `Set` writes the whole block.
        unsafe { out.assume_init() }
    }
}

pub(crate) struct Argon2Memory {
    // One reservation per lane, never given a length: `set` says what is
    // initialized. Separate, since one allocation of RFC 9106's first
    // recommendation, 2 GiB, passes `isize::MAX` on 32-bit targets.
    lanes: Vec<Vec<Argon2Block>>,
    lane_len: usize,
    // How many blocks from the start of each lane are set.
    set: Vec<usize>,
}

    pub(crate) fn new(lanes: usize, lane_len: usize) -> Result<Self, Error> {
        // Built apart from `Self`, so a failed reservation frees the earlier
        // ones without `drop` writing to their untouched pages.
        let mut reserved = Vec::new();
        let mut set = Vec::new();
        reserved
            .try_reserve_exact(lanes)
            .and_then(|()| set.try_reserve_exact(lanes))
            .map_err(|_| Error::OutOfMemory)?;
        for _ in 0..lanes {
            let mut lane = Vec::new();
            lane.try_reserve_exact(lane_len)
                .map_err(|_| Error::OutOfMemory)?;
            reserved.push(lane);
        }
        set.resize(lanes, 0);
        Ok(Self {
            lanes: reserved,
            lane_len,
            set,
        })
    }

    pub(crate) fn push(&mut self, lane: usize, block: Argon2Block) {
        let column = self.set[lane];
        assert!(column < self.lane_len);
        self.lanes[lane].spare_capacity_mut()[column].write(block);
        self.set[lane] += 1;
    }

    pub(crate) fn block(&self, lane: usize, column: usize) -> &Argon2Block {
        assert!(column < self.set[lane]);
        // SAFETY: the block lies in the lane's reservation, since `set`
        // counts no further than `lane_len`, and is set.
        unsafe { &*self.lanes[lane].as_ptr().add(column) }
    }

    pub(crate) fn prefetch(&self, g: Argon2Kernel, (lane, column): (u32, usize)) {
        if let Some(lane) = self.lanes.get(lane as usize) {
            g.prefetch(lane.as_ptr().wrapping_add(column));
        }
    }

    pub(crate) fn compress(
        &mut self,
        g: Argon2Kernel,
        (lane, column): (usize, usize),
        (reference_lane, reference_column): (usize, usize),
    ) {
        let previous = match column {
            0 => self.lane_len - 1,
            _ => column - 1,
        };
        let set = self.set[lane];
        assert!(column < self.lane_len && column <= set && previous < set);
        assert!(reference_column < self.set[reference_lane]);
        assert!(previous != column && (reference_lane, reference_column) != (lane, column));

        let (before, rest) = self.lanes.split_at_mut(lane);
        let (current, after) = rest
            .split_first_mut()
            .expect("set[lane] above indexed lane, so lanes has one from lane on");
        let other = match reference_lane < lane {
            true => Some(&before[reference_lane]),
            false => after.get(reference_lane.wrapping_sub(lane + 1)),
        };
        let (head, rest) = current.spare_capacity_mut().split_at_mut(column);
        let (out_block, tail) = rest
            .split_first_mut()
            .expect("column < lane_len, asserted, and the lane reserved lane_len blocks");
        let pick = |i: usize| match i < column {
            true => &head[i],
            false => &tail[i - column - 1],
        };
        // SAFETY: both are set, as asserted above, and another lane's block
        // lies in its reservation, since its `set` counts no further than
        // `lane_len`.
        let (previous, reference) = unsafe {
            (
                pick(previous).assume_init_ref(),
                match other {
                    Some(other) => &*other.as_ptr().add(reference_column),
                    None => pick(reference_column).assume_init_ref(),
                },
            )
        };
        match column == set {
            true => {
                g.compress(previous, reference, Argon2Out::Set(out_block));
                self.set[lane] += 1;
            }
            // SAFETY: the block is set, since `column` is below `set`.
            false => g.compress(
                previous,
                reference,
                Argon2Out::Xor(unsafe { out_block.assume_init_mut() }),
            ),
        }
    }

```
-/

namespace rind.argon2

open low.generic.argon2

/-- Shared-borrow variants of the mutable option operations in Rind.Core. -/
def core.option.Option.as_deref {T U : Type _} (inst : core.ops.deref.Deref T U) :
    Option T → Result (Option U)
  | none => ok none
  | some x => do
    let y ← inst.deref x
    ok (some y)

def core.option.Option.unwrap_or_default {T : Type _} (inst : core.default.Default T) :
    Option T → Result T
  | some x => ok x
  | none => inst.default

def Shared0Slice.Insts.CoreDefaultDefault.default (T : Type _) : Result (Slice T) :=
  ok (Slice.new T)

def core.result.Result.is_err {T E : Type _} : core.result.Result T E → Result Bool
  | .Err _ => ok true
  | .Ok _ => ok false

/-- Reserving capacity leaves the vector's elements unchanged, even on failure. -/
opaque reserveSucceeds : Nat → Nat → Bool

def alloc.vec.Vec.try_reserve_exact {T : Type _} (_A : Type _) (v : alloc.vec.Vec T)
    (n : Usize) : Result (core.result.Result Unit alloc.collections.TryReserveError × alloc.vec.Vec T) :=
  ok (if reserveSucceeds v.val.length n.val then .Ok () else .Err (), v)

/-- CPU guards have no output in the functional model. -/
def low.entry.Entry.new_secret : Result low.entry.Entry := ok ()
def low.entry.Entry.assert_held : Result Unit := ok ()
def low.mcdt.Mcdt.enter : Result low.mcdt.Mcdt := ok ()
def low.ct.opaque_u64 (x : U64) : Result U64 := ok x

/-- Target-specific contracts still required by verification and dispatch. -/
opaque low.cpu.ct_compare_16 : Std.Array U8 16#usize → Std.Array U8 16#usize → Result Usize
opaque low.cpu.ct_compare_bytes : Slice U8 → Slice U8 → Result U8
opaque low.Argon2Kernel.new : Result low.Argon2Kernel
opaque low.generic.zeroise.zeroise {T : Type _} :
  low.generic.zeroise.Zeroable T → Slice T → Result (Slice T)

/-- G(`x`, `y`), whose value the proofs leave unspecified. -/
opaque low.argon2G : low.Argon2Kernel → Argon2Block → Argon2Block → Argon2Block

/-- Whether the allocator grants every reservation `Argon2Memory::new` asks for. -/
opaque low.argon2Allocates : Usize → Usize → Bool

/-- The contents of blocks never set, which nothing reads. -/
opaque low.argon2Unset : Nat → Nat → Argon2Block

def low.generic.argon2.Argon2Kernel.g (g : low.Argon2Kernel) (x y : Argon2Block) :
    Result Argon2Block :=
  ok (low.argon2G g x y)

/-- The word-by-word xor `Argon2Out::Xor` writes. -/
def low.argon2Xor (x y : Argon2Block) : Argon2Block :=
  Std.Array.make 128#usize (List.zipWith (· ^^^ ·) x.val y.val) (by simp)

/-- `self.set[lane]`, which panics past the last lane. -/
def low.generic.argon2.Argon2Memory.count (memory : Argon2Memory) (lane : Usize) : Result Usize :=
  Result.ofOption memory.set[lane.val]? .arrayOutOfBounds

/-- The memory with `block` at `lane` and `column`. -/
def low.generic.argon2.Argon2Memory.write (memory : Argon2Memory) (lane column : Nat) (block : Argon2Block) :
    Argon2Memory :=
  { memory with blocks := fun l c => if l = lane ∧ c = column then block else memory.blocks l c }

def low.generic.argon2.Argon2Memory.new (lanes lane_len : Usize) : Result (core.result.Result Argon2Memory error.Error) :=
  ok (if low.argon2Allocates lanes lane_len then
      .Ok { lane_len, set := List.replicate lanes.val 0#usize, blocks := low.argon2Unset }
    else .Err .OutOfMemory)

def low.generic.argon2.Argon2Memory.push (memory : Argon2Memory) (lane : Usize) (block : Argon2Block) :
    Result Argon2Memory := do
  let column ← memory.count lane
  massert (column < memory.lane_len)
  let next ← column + 1#usize
  ok { memory.write lane.val column.val block with set := memory.set.set lane.val next }

def low.generic.argon2.Argon2Memory.block (memory : Argon2Memory) (lane column : Usize) : Result Argon2Block := do
  let set ← memory.count lane
  massert (column < set)
  ok (memory.blocks lane.val column.val)

/-- A prefetch hint, which changes nothing the traversal reads. -/
def low.generic.argon2.Argon2Memory.prefetch (_memory : Argon2Memory) (_g : low.Argon2Kernel)
    (_reference : U32 × Usize) : Result Unit :=
  ok ()

def low.generic.argon2.Argon2Memory.compress (memory : Argon2Memory) (g : low.Argon2Kernel)
    (destination reference : Usize × Usize) : Result Argon2Memory := do
  let (lane, column) := destination
  let (reference_lane, reference_column) := reference
  let previous ← if column.val = 0 then memory.lane_len - 1#usize else column - 1#usize
  let set ← memory.count lane
  massert (column < memory.lane_len ∧ column ≤ set ∧ previous < set)
  let referenceSet ← memory.count reference_lane
  massert (reference_column < referenceSet)
  massert (previous ≠ column ∧ (reference_lane, reference_column) ≠ (lane, column))
  let out := low.argon2G g (memory.blocks lane.val previous.val)
    (memory.blocks reference_lane.val reference_column.val)
  if column = set then
    let next ← set + 1#usize
    ok { memory.write lane.val column.val out with set := memory.set.set lane.val next }
  else
    ok (memory.write lane.val column.val (low.argon2Xor (memory.blocks lane.val column.val) out))

end rind.argon2
