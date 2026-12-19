module
public import VerifiedGarbage.Impl.MlKem.AArch64.Compress
public import VerifiedGarbage.Impl.Tbl.AArch64
public import VerifiedGarbage.Impl.Sha3.AArch64.CallForm


/-!
# ML-DSA on AArch64: calls with their arguments

The top-level functions (`vg_mldsa*_keygen`, `vg_mldsa*_sign`,
`vg_mldsa*_verify`) are sequences of calls on buffers whose addresses they
keep in callee-saved registers. A buffer is at `p.1 + p.2` for a pointer `p`
(a register and an offset). Each call is preceded by the moves of its
arguments into their registers (`glue`: an `add`, or a `movz` (and `movk`s)
and an `add`, for a pointer; a `movz` (and `movk`s) for an integer).
-/

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.Call

open VG.AArch64

/-- A pointer: a register and an offset. -/
abbrev Ptr := Reg × Nat

/-- `scratch + off`: the functions keep the address of their working space in `x28`. -/
abbrev sc (off : Nat) : Ptr := (.x28, off)

/-- `d ← v`: a `movz`, and a `movk` for `v ≥ 2¹⁶` (three for `v ≥ 2³²`, which no code here moves). -/
def movV (d : Reg) (v : Nat) : List Instr :=
  if v < 65536 then [.movz .x d (BitVec.ofNat 16 v) 0]
  else if v < 4294967296 then 
    [.movz .w d ((BitVec.ofNat 32 v).extractLsb' 0 16) 0, .movk .w d ((BitVec.ofNat 32 v).extractLsb' 16 16) 1]
  else Impl.Tbl.AArch64.const64 d (BitVec.ofNat 64 v)

/-- `d ← b + off` (for `d ≠ b`). -/
def lea (d b : Reg) (off : Nat) : List Instr :=
  if off < 4096 then [.addImm .x d b off] else movV d off ++ ([.add .x d b d] : List Instr)

/-- An argument: a pointer, or an integer (an immediate). -/
inductive Arg
  | ptr (p : Ptr)
  | imm (v : Nat)

/-- `d ← a`. -/
def Arg.instrs (d : Reg) : Arg → List Instr
  | .ptr p => lea d p.1 p.2
  | .imm v => movV d v

/-- The moves of the arguments `as` into their registers. -/
def glue : List (Reg × Arg) → List Instr
  | [] => []
  | (d, a) :: as => a.instrs d ++ glue as

/-- The moves of the arguments, then a call, by the address at `sp + off` if `via`. -/
def callAt (name : String) (c : Prog isa) (as : List (Reg × Arg)) (via : Bool := false) (off : Nat := 0) :
    Prog isa :=
  .seq (.block (glue as)) (Impl.Sha3.AArch64.callAs via off name c)

/-- The byte `v` to `p` (`p.2 < 4096`), through `x9`. -/
def setB (p : Ptr) (v : Nat) : List Instr := [.movz .x .x9 (BitVec.ofNat 16 v) 0, .strb .x9 p.1 p.2]

/-- Where the two index bytes of seed `j` of the three-way sampler are in the working space
(key generation, signing and verification keep its three 34-byte seeds at 1408). -/
def oIdx (j : Nat) : Nat := 1408 + 34 * j + 32

/-- The index bytes of the three seeds, `x9`'s, which the functions that sample matrices share. -/
def idxLeaf : Prog isa :=
  .block ((List.range 3).flatMap fun j =>
    [.strb .x9 .x28 (oIdx j), .lsr .x .x9 .x9 8, .strb .x9 .x28 (oIdx j + 1), .lsr .x .x9 .x9 8])

/-- The index bytes of entries `e`, `e + 1` and `e + 2` of a matrix with rows of `l`: the column, then
the row, of each. -/
def idxBytes (l e : Nat) : Nat :=
  (e % l + 256 * (e / l)) + 65536 * ((e + 1) % l + 256 * ((e + 1) / l)) +
    4294967296 * ((e + 2) % l + 256 * ((e + 2) / l))

/-- The index bytes of entries `e`, `e + 1` and `e + 2` to the three seeds. -/
def setIdx3 (l e : Nat) : Prog isa :=
  .seq (.block (Impl.Tbl.AArch64.const64 .x9 (BitVec.ofNat 64 (idxBytes l e))))
    (.call "vg_mldsa_seed_indices" idxLeaf)

/-- `x24 ← x24 ∧ w0`, in 32 bits (a callee's `u32` result is `w0`, and the
upper half of `x0` is unspecified): the AND of the results that decide
whether the function goes on. -/
def and24 : List Instr := [.logic .and .w .x24 .x24 .x0]

/-- `f a, f (a + 1), …, f (a + n - 1)`, in sequence. -/
def seqR (f : Nat → Prog isa) (a : Nat) : Nat → Prog isa
  | 0 => .block []
  | n + 1 => .seq (f a) (seqR f (a + 1) n)

end VG.Impl.MlDsa.AArch64.Call
