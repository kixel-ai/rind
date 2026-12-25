module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import RindIsa.X86_64
public import Rind.Exec.Keccak
public import Rind.Abi
public import Aeneas
@[expose] public section

/-!
# What Rust hands the blocks of `sha3_keccak_lanes`

Interleaved Keccak states are rows of 64-bit words: word `j` of row `k` is lane `k` of state `j`.
`KeccakLanesProof` and `KeccakWordsProof` prove the blocks against these terms, and
`KeccakLanesBridge` finds them in the buffers Rust passes.
-/

open Aeneas Aeneas.Std VG VG.X86_64

namespace rind.x86_64.keccakLanes

/-- The `n` rows of `c` words at `a`. -/
def rows (mem : Mem) (a : Addr) (c n : Nat) : List (List (BitVec 64)) :=
  (List.range n).map fun i => (List.range c).map fun j => mem.readW (a + BitVec.ofNat 64 (8 * (c * i + j))) 64

/-- The rows a Rust array holds. -/
def bits {c n : Usize} (a : Std.Array (Std.Array U64 c) n) : List (List (BitVec 64)) :=
  a.val.map fun r => r.val.map (·.bv)

/-- State `j` of interleaved rows. -/
def state (v : List (List (BitVec 64))) (j : Nat) : List (BitVec 64) :=
  (List.range 25).map fun k => (v[k]!)[j]!

/-- The `c` columns of `v`'s first `n` rows, as rows. -/
def transpose (v : List (List (BitVec 64))) (c n : Nat) : List (List (BitVec 64)) :=
  (List.range c).map fun j => (List.range n).map fun i => (v[i]!)[j]!

/-- What no block changes but vector registers, flags, memory and declared general registers. -/
def other (s : Rind.X86_64.State) := (s.vg.rd, s.vg.wr, s.vg.mxcsr, s.vg.syms, s.lo, s.k)

/-- `zmm16`–`zmm31`, which the blocks that only move words leave alone. -/
def high (s : Rind.X86_64.State) := (s.vg.ymmH, s.vg.zmmHiH)

/-- Rust's entry: shared bytes at RSI and exclusive ones at RDI, which are apart. -/
structure Pre (src dst : Nat) (s : Rind.X86_64.State) : Prop where
  rd : s.vg.rd = [⟨s.vg.gpr .rsi, src⟩]
  wr : s.vg.wr = [⟨s.vg.gpr .rdi, dst⟩]
  sep : Region.Disjoint ⟨s.vg.gpr .rsi, src⟩ ⟨s.vg.gpr .rdi, dst⟩

/-- The buffers' addresses are public; their contents and every vector register are not. -/
def Public (s t : Rind.X86_64.State) : Prop :=
  s.vg.gpr .rdi = t.vg.gpr .rdi ∧ s.vg.gpr .rsi = t.vg.gpr .rsi

/-- What a block may change: the general registers `gs`, flags, vector registers, and the `len`
bytes at RDI. -/
structure Frame (gs : List Reg) (len : Nat) (s u : Rind.X86_64.State) : Prop where
  gpr : ∀ g, g ∉ gs → u.vg.gpr g = s.vg.gpr g
  other : other u = other s
  mem : abi.Outside [⟨s.vg.gpr .rdi, len⟩] s.vg.mem u.vg.mem

/-- `CONSTANTS`: each round constant four times. -/
def constants : List (BitVec 64) := [
   0x0000000000000001, 0x0000000000000001, 0x0000000000000001, 0x0000000000000001,
   0x0000000000008082, 0x0000000000008082, 0x0000000000008082, 0x0000000000008082,
   0x800000000000808A, 0x800000000000808A, 0x800000000000808A, 0x800000000000808A,
   0x8000000080008000, 0x8000000080008000, 0x8000000080008000, 0x8000000080008000,
   0x000000000000808B, 0x000000000000808B, 0x000000000000808B, 0x000000000000808B,
   0x0000000080000001, 0x0000000080000001, 0x0000000080000001, 0x0000000080000001,
   0x8000000080008081, 0x8000000080008081, 0x8000000080008081, 0x8000000080008081,
   0x8000000000008009, 0x8000000000008009, 0x8000000000008009, 0x8000000000008009,
   0x000000000000008A, 0x000000000000008A, 0x000000000000008A, 0x000000000000008A,
   0x0000000000000088, 0x0000000000000088, 0x0000000000000088, 0x0000000000000088,
   0x0000000080008009, 0x0000000080008009, 0x0000000080008009, 0x0000000080008009,
   0x000000008000000A, 0x000000008000000A, 0x000000008000000A, 0x000000008000000A,
   0x000000008000808B, 0x000000008000808B, 0x000000008000808B, 0x000000008000808B,
   0x800000000000008B, 0x800000000000008B, 0x800000000000008B, 0x800000000000008B,
   0x8000000000008089, 0x8000000000008089, 0x8000000000008089, 0x8000000000008089,
   0x8000000000008003, 0x8000000000008003, 0x8000000000008003, 0x8000000000008003,
   0x8000000000008002, 0x8000000000008002, 0x8000000000008002, 0x8000000000008002,
   0x8000000000000080, 0x8000000000000080, 0x8000000000000080, 0x8000000000000080,
   0x000000000000800A, 0x000000000000800A, 0x000000000000800A, 0x000000000000800A,
   0x800000008000000A, 0x800000008000000A, 0x800000008000000A, 0x800000008000000A,
   0x8000000080008081, 0x8000000080008081, 0x8000000080008081, 0x8000000080008081,
   0x8000000000008080, 0x8000000000008080, 0x8000000000008080, 0x8000000000008080,
   0x0000000080000001, 0x0000000080000001, 0x0000000080000001, 0x0000000080000001,
   0x8000000080008008, 0x8000000080008008, 0x8000000080008008, 0x8000000080008008]

/-- The 96 words at `a`. -/
def words (mem : Mem) (a : Addr) : List (BitVec 64) :=
  (List.range 96).map fun i => mem.readW (a + BitVec.ofNat 64 (8 * i)) 64

/-- The states at RDI and `CONSTANTS` at RSI. -/
structure PermutePre (s : Rind.X86_64.State) : Prop extends Pre 768 1600 s where
  table : words s.vg.mem (s.vg.gpr .rsi) = constants

/-- Each of the eight states, permuted. -/
structure Permuted (s u : Rind.X86_64.State) : Prop extends Frame [.rax, .rsi] 1600 s u where
  out : ∀ k < 25, (rows u.vg.mem (s.vg.gpr .rdi) 8 25)[k]! =
    (List.range 8).map fun j => (rind.spec.keccak 24 (state (rows s.vg.mem (s.vg.gpr .rdi) 8 25) j))[k]!

/-- `n` rows of `c` words, transposed. -/
structure Moved (c n : Nat) (s u : Rind.X86_64.State) : Prop extends Frame [.rax] (8 * (n * c)) s u where
  high : high u = high s
  out : rows u.vg.mem (s.vg.gpr .rdi) n c = transpose (rows s.vg.mem (s.vg.gpr .rsi) c n) c n

theorem rows_get (mem : Mem) (a : Addr) {c n i j : Nat} (hi : i < n) (hj : j < c) :
    ((rows mem a c n)[i]!)[j]! = mem.readW (a + BitVec.ofNat 64 (8 * (c * i + j))) 64 := by
  simp [rows, hi, hj]

end rind.x86_64.keccakLanes
