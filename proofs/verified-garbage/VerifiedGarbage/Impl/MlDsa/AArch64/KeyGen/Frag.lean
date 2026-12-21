module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.MatrixMask
public import VerifiedGarbage.Impl.MlDsa.AArch64.Call
public import VerifiedGarbage.Impl.MlKem.AArch64.Top

/-!
# ML-DSA on AArch64: the pieces of the top-level functions

`vg_mldsa*_keygen` and `vg_mldsa*_verify` are sequences of calls of ML-DSA's
polynomial primitives (`vg_mldsa_*`, `Proof/MlDsa/Contract.lean`) and of the SHA-3
sponge functions, on buffers in their working space `scratch` (whose address
they keep in `x28`) and their arguments (whose addresses they keep in `x25`,
`x26` and `x27`): callee-saved registers, which the functions they call keep.
They keep the AND of the results of the calls so far in `x24`, and save
their caller's `x24`–`x28` and `x30` (the return address, which each call
overwrites) in `scratch`, at `SV`; they use no stack of their own.

A buffer is at `p.1 + p.2` for a pointer `p` (a register and an offset).
Each call is preceded by the moves of its arguments into their registers
(`callAt`, `Impl/MlDsa/AArch64/Call.lean`).

The code is generic in the primitives it calls (`Prims`, their code), so
that it can be proven for any implementations of them.
-/

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.KeyGen

open VG.AArch64 VG.Impl.MlDsa.AArch64.Call

/-- Where the caller's `x24`–`x28` and `x30` are saved in `scratch`. -/
def SV : Nat := 840

/-! ## The primitives -/

/-- The code of the primitives `vg_mldsa_*` that key generation and
verification call. -/
structure Prims where
  suffix : String := ""
  /-- The suffix of `rej3`, which calls only the paired-state kernels. -/
  pairSuffix : String := ""
  ntt : Prog isa
  rejNtt : Prog isa
  rej3 : Prog isa
  ball : Prog isa
  normLt : Prog isa
  bitUnpack : Prog isa
  unpackT1 : Prog isa
  hintUnpack : Prog isa

section
variable (P : Prims) (ss : Ptr)

def rejNttAt (seed a : Ptr) (via : Bool := false) : Prog isa :=
  callAt ("vg_mldsa_rej_ntt_poly" ++ P.suffix) P.rejNtt [(.x0, .ptr seed), (.x1, .ptr a), (.x2, .ptr ss)] via 40

/-- Three `RejNTTPoly` outputs, with 102 bytes of seeds and 8192 bytes of scratch. -/
def rej3At (seed a : Ptr) (via : Bool := false) : Prog isa :=
  callAt ("vg_mldsa_rej_ntt_poly3" ++ P.pairSuffix) P.rej3 [(.x0,.ptr seed),(.x1,.ptr a),(.x2,.ptr ss)] via 8

def ballAt (ct : Ptr) (len tau : Nat) (c : Ptr) : Prog isa :=
  callAt ("vg_mldsa_sample_in_ball" ++ P.suffix) P.ball
    [(.x0, .ptr ct), (.x1, .imm len), (.x2, .imm tau), (.x3, .ptr c), (.x4, .ptr ss)]

def normLtAt (f : Ptr) (bound : Nat) : Prog isa :=
  callAt "vg_mldsa_norm_lt" P.normLt [(.x0, .ptr f), (.x1, .imm bound)]

def bitUnpackAt (v : Ptr) (len a b : Nat) (f : Ptr) : Prog isa :=
  callAt "vg_mldsa_bit_unpack" P.bitUnpack
    [(.x0, .ptr v), (.x1, .imm len), (.x2, .imm a), (.x3, .imm b), (.x4, .ptr f)]

def unpackT1At (v f : Ptr) : Prog isa :=
  callAt "vg_mldsa_unpack_t1" P.unpackT1 [(.x0, .ptr v), (.x1, .ptr f)]

def hintUnpackAt (y : Ptr) (len omega : Nat) (h : Ptr) (hlen : Nat) : Prog isa :=
  callAt "vg_mldsa_hint_bit_unpack" P.hintUnpack
    [(.x0, .ptr y), (.x1, .imm len), (.x2, .imm omega), (.x3, .ptr h), (.x4, .imm hlen)]

end

/-! ## Results -/

/-- The polynomial at `a` masked by the result `w0` of the sampler that wrote it. -/
abbrev mask (a : Ptr) : Prog isa := Optimized.MatrixMask.code a 256

/-- Mask three consecutive sampled polynomials with their common result, which is public:
only if it is 0, since 1 leaves them as they are. -/
def mask3 (a : Ptr) : Prog isa := .ite (.nonzero .w .x0) (.block []) (Optimized.MatrixMask.code a 768)

/-- A sampler's call, its result ANDed into `x24`, and its output masked. -/
def sampled (call : Prog isa) (a : Ptr) : Prog isa :=
  .seq call (.seq (.block and24) (mask a))

/-- `c` if `x24 ≠ 0`. -/
def ifOk (c : Prog isa) : Prog isa := .ite (.nonzero .x .x24) c (.block [])

/-! ## The sponge -/

/-- `H` (SHAKE256) of the pieces `ins` to the pieces `outs`, with the Keccak
state at `scratch + 0` and its working space at `scratch + 200`. -/
def shake256With (c : Impl.Sha3.AArch64.Callee) (ins outs : List Impl.MlKem.AArch64.Piece)
    (via : Bool := false) : Prog isa :=
  Impl.MlKem.AArch64.hashWith c .x28 0 200 136 0x1f ins outs via

/-! ## Entry and exit -/

/-- The registers saved at `scratch + SV + 8k`. -/
def savedRegs : List Reg := [.x24, .x25, .x26, .x27, .x28, .x30]

/-- Save the caller's registers in `scratch` (in `x3`), keep `scratch` in
`x28` and the other arguments in `x25`–`x27`, and `x24 ← 1`. -/
def pro : List Instr :=
  (List.range 6).map (fun k => .str .x (savedRegs.getD k .x0) .x3 (SV + 8 * k)) ++
    ([.addImm .x .x25 .x0 0, .addImm .x .x26 .x1 0, .addImm .x .x27 .x2 0, .addImm .x .x28 .x3 0,
      .movz .x .x24 1 0] : List Instr)

/-- Return `x24` (in `x0`), and restore the caller's registers (`x28` last). -/
def epi : List Instr :=
  [.addImm .x .x0 .x24 0, .ldr .x .x30 .x28 (SV + 40), .ldr .x .x24 .x28 SV, .ldr .x .x25 .x28 (SV + 8),
    .ldr .x .x26 .x28 (SV + 16), .ldr .x .x27 .x28 (SV + 24), .ldr .x .x28 .x28 (SV + 32)]

end VG.Impl.MlDsa.AArch64.KeyGen
