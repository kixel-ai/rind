module

public import VerifiedGarbage.Impl.MlKem.AArch64.FixedHashCallers
public import VerifiedGarbage.Impl.Sha3.AArch64.Hybrid.X3
public import VerifiedGarbage.Impl.MlKem.AArch64.Paired

/-! # ML-KEM encapsulation hashing `ek` inside the paired matrix sampling

The paired encapsulation computes `H(ek) = SHA3-256(ek)` in the third
state of `vg_keccak_f1600_x3`, while the paired SHAKE128 streams of the
matrix run in its vector state, instead of with separate permutations before
the matrix:

1. the prologue, `m` and `ρ`, and the all-zero third state at `ST` of
   `scratch` (`startH`);
2. the matrix (`Kem16P.matrixP`), whose first `hashPairs` pairs each make their
   three main squeezes with `x3` calls (`pair3`), each after XORing the next
   136-byte block of `ek` into the third state (`absorbBlock`; the last block
   is partial, and carries SHA3-256's padding `0x06 … 0x80`);
3. `H(ek)`, the first 32 bytes of the third state, into `HB`, and
   `G(m ‖ H(ek))` (`tailH`), right after those pairs, so that the rest of the
   matrix computes PRF outputs in its idle Keccak states (`Kem16P`);
4. noise, `u`, `v` and the epilogue.

Only the public lengths decide which blocks are absorbed when; the third
state's pointer is `scratch`'s. Key generation (`Kem16P.keyGen`) uses the same
pairs (`pairM`), each absorbing up to three blocks of the part of `ek` its
rows have encoded so far.
-/

@[expose] public section

namespace VG.Impl.MlKem.AArch64.Hybrid
open VG VG.AArch64 VG.Impl.MlKem.AArch64 VG.Impl.MlKem.AArch64.KEM

/-- The message the third state absorbs: `len` bytes at `r + base`, padded
with the suffix `sfx` (rate 136). -/
structure HSrc where
  r : Reg
  base : Nat
  len : Nat
  sfx : Nat

/-- `ek`, for SHA3-256 (`H`). -/
def ekSrc (L : KemLay) : HSrc := ⟨.x25, 0, L.ekLen, 6⟩

/-- The number of 136-byte blocks of `pad(M)`. -/
def blocks (S : HSrc) : Nat := S.len / 136 + 1

/-- The pairs of the matrix whose main squeezes absorb the message: three blocks each. -/
def hashPairs (S : HSrc) : Nat := blocks S / 3

/-- XOR the `n` words at `r + eo` into the first `n` lanes of the third state
(at `scratch + ST`, `ST = 0`). -/
def absorbWords (r : Reg) (eo n : Nat) : List Instr :=
  (List.range n).flatMap fun w =>
    [.ldr .x .x9 r (eo + 8 * w), .ldr .x .x10 .x28 (8 * w), .logic .eor .x .x9 .x9 .x10,
      .str .x .x9 .x28 (8 * w)]

/-- XOR the byte `value` into byte `off` of `scratch`. -/
def xorByte (off value : Nat) : List Instr :=
  [.ldrb .x9 .x28 off, .movz .x .x10 (BitVec.ofNat 16 value) 0, .logic .eor .x .x9 .x9 .x10, .strb .x9 .x28 off]

/-- Block `b` of `pad(M)` (rate 136, suffix `S.sfx`) into the third state. -/
def absorbBlock (S : HSrc) (b : Nat) : List Instr :=
  if 136 * b + 136 ≤ S.len then absorbWords S.r (S.base + 136 * b) 17
  else absorbWords S.r (S.base + 136 * b) ((S.len - 136 * b) / 8) ++
    xorByte (S.len - 136 * b) S.sfx ++ xorByte 135 128

/-- `vg_keccak_f1600_x3` on the pair at `x19`, the third state at `scratch`
(`ST = 0`) and its working space at `x19 + 1536`, keeping `x30` after it. -/
def x3call (sha3 : Bool) (via : Bool := false) : Prog isa :=
  .seq (.block [.addImm .x .x2 .x19 1536, .str .x .x30 .x2 128, .addImm .x .x0 .x19 0,
      .addImm .x .x1 .x28 0])
    (.seq (Impl.Sha3.AArch64.callAs via 8 (Impl.Sha3.AArch64.Hybrid.X3.name sha3) (Impl.Sha3.AArch64.Hybrid.X3.code sha3))
      (.block [.ldr .x .x30 .x19 1664]))

/-- Block `b` of `pad(M)` into the third state: a whole block by a function
shared by every pair, which reads it at `x1`. -/
def absorbStep (S : HSrc) (b : Nat) : Prog isa :=
  if 136 * b + 136 ≤ S.len then
    .seq (.block (ptrTo .x1 S.r (S.base + 136 * b)))
      (Paired.linked "vg_mlkem_absorb_136" (.block (absorbWords .x1 0 17)))
  else .block (absorbBlock S b)

/-- One main squeeze absorbing block `b`. -/
def step3 (sha3 : Bool) (S : HSrc) (b : Nat) (via : Bool := false) : Prog isa :=
  .seq (absorbStep S b) (.seq (x3call (via := via) sha3) Paired.squeezeTailCall)

/-- A main squeeze absorbing no block: `vg_keccak_f1600_x2` alone. -/
abbrev plainStep (sha3 : Bool) (via : Bool := false) : Prog isa := Paired.plainStep (via := via) sha3

/-- Main squeeze `k` of a pair absorbing blocks `j`, …, `j + m - 1`. -/
def stepM (sha3 : Bool) (S : HSrc) (j m k : Nat) (via : Bool := false) : Prog isa :=
  if k < m then step3 (via := via) sha3 S (j + k) else plainStep (via := via) sha3

/-- The three main squeezes of a pair, the first `m` absorbing blocks `j`, …, `j + m - 1`. -/
def squeezeM (sha3 : Bool) (S : HSrc) (j m : Nat) (via : Bool := false) : Prog isa :=
  .seq (stepM (via := via) sha3 S j m 0) (.seq (stepM (via := via) sha3 S j m 1) (stepM (via := via) sha3 S j m 2))

/-- `Paired.pair` with `squeezeM` for the three main squeezes, its seed at `sb`,
its working space at `ss` and its entries at `off`. -/
def pairM (sha3 : Bool) (sb ss off : Nat) (L : KemLay) (S : HSrc) (a j m : Nat) (w16 : Bool := false) (via : Bool := false) : Prog isa :=
  seqs [Paired.initCall sb ss a (a+1) L.k, squeezeM (via := via) sha3 S j m,
    Paired.rejectBoth (off+1024*a) (off+1024*(a+1)) w16,
    .ite (.zero .x .x6) (Paired.extraPairCall (via := via) sha3 w16) (.block []),
    .block ((Paired.saved.zipIdx.reverse.map fun (r,i) => .ldr .x r .x19 (1800+8*i)))]

/-- `Paired.pair` (encapsulation) whose three main squeezes absorb blocks `3i`, `3i + 1`
and `3i + 2`. -/
def pair3 (sha3 : Bool) (L : KemLay) (S : HSrc) (a i : Nat) (w16 : Bool := false) (via : Bool := false) : Prog isa :=
  pairM (via := via) sha3 SB SS AH L S a (3 * i) 3 w16

/-- The prologue, `m`, the all-zero third state and `ρ`. -/
def startH (L : KemLay) : Prog isa :=
  .block (L.kemPrologue 4 [0,2,3,4] ++ copy32 .x1 0 .x28 MB ++ zeroState .x28 KEM.ST ++
    copy32 .x25 (384*L.k) .x28 SB)

/-- `H(ek)` into `HB`, and `G(m ‖ H(ek))` into `key` and `RB`. -/
def tailH (hash : FixedHashCallers.HashFn) : Prog isa :=
  .seq (.block (copy32 .x28 KEM.ST .x28 HB))
    (hash .x28 KEM.ST WK 72 6 [⟨.x28,MB,32⟩,⟨.x28,HB,32⟩] [⟨.x26,0,32⟩,⟨.x28,RB,32⟩])

end VG.Impl.MlKem.AArch64.Hybrid
