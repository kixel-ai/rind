module

public import VerifiedGarbage.Impl.MlDsa.AArch64.KeyGen.Frag
public import VerifiedGarbage.Spec.MlDsa
public import VerifiedGarbage.Impl.MlKem.AArch64.KeyGen

/-!
# ML-DSA on AArch64: `vg_mldsa44_keygen`, `vg_mldsa65_keygen`, `vg_mldsa87_keygen`

`keyGen P p (seed = x0, pk = x1, sk = x2, scratch = x3) -> w0`:
`ML-DSA.KeyGen_internal(ξ)` (FIPS 204 Algorithm 6) of the parameter set
`p`, with `ξ` at `seed`, as calls of the primitives `P` and of the SHA-3
sponge functions (`Frag.lean`). It keeps `seed` in `x25`, `pk` in `x26`,
`sk` in `x27` and `scratch` in `x28`, and the AND of the results of the
samplers in `x24`.

The layout of `scratch` (in bytes): the Keccak state at 0 and the sponge
functions' working space at 200, the saved registers at 840; `k` and `ℓ`
at 896 (`oKL`); `(ρ, ρ′, K)` at 1024 (`oHX`, 128 bytes); the seed of
`RejNTTPoly` at 1152 (`oSA`, 34 bytes) and of `RejBoundedPoly` at 1216
(`oSB`, 66 bytes); the seeds of a sampler of several polynomials at 1408 (`oSA4`, 34 or
66 bytes each); the working space of the primitives at 2048 (2048 bytes), and of
the sampler of `s₁ ‖ s₂` (`OptimizedSecrets.lean`);
polynomials of 1024 bytes from 4096 (`oP j`): `Â[r, s]` is polynomial
`rℓ + s`, `s₁[j]` (then `ŝ₁[j]`) polynomial `kℓ + j`, `s₂[i]` polynomial
`kℓ + ℓ + i`, and `t` the one after them; and those samplers' working
space after that (`oR4`, 8 KiB).

1. `(ρ, ρ′, K) = H(ξ ‖ k ‖ ℓ, 128)`, and `ρ` and `ρ′` to the seeds.
2. `Â[r, s] = RejNTTPoly(ρ ‖ s ‖ r)` and `s₁ ‖ s₂ = RejBoundedPoly(ρ′ ‖ r ‖ 0)`
   (`ExpandA`, `ExpandS`), three polynomials per call of a sampler,
   where they can. After each call, `x24 ← x24 ∧ result`. A failed sampler of
   `Â`'s entries has its polynomials zeroed (`mask`; `mask3`, which branches on
   the sampler's public result), and that of `s₁ ‖ s₂` gives small polynomials
   whatever it returns, so that every polynomial is reduced, and small.
3. `ρ` and `K` to `sk`; `s₁` and `s₂`, `BitPack`ed, to `sk`; `ŝ₁ = NTT(s₁)`.
4. For each row `i`: `t = NTT⁻¹(Σⱼ Â[i, j] ŝ₁[j])`; then `Power2Round` of
   `t + s₂[i]`, and `t₁` `SimpleBitPack`ed to `pk`, `t₀` `BitPack`ed to `sk`, in
   one call (`Optimized/RowPack.lean`); `ρ` to `pk`.
5. `tr = H(pk, 64)` to `sk`; return `x24`.

Every address and branch depends only on the pointers, but for what the
samplers leak (`ρ` and which half-bytes `RejBoundedPoly` rejects).
-/

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.KeyGen

variable (c : Impl.Sha3.AArch64.Callee)

open VG.AArch64 VG.Impl.MlDsa.AArch64.Call
open VG.Impl.MlKem.AArch64 (copy32)
open VG.Spec.MlDsa (Params bitlen)

/-! ## The layout of the working space -/

def oKL : Nat := 896
def oHX : Nat := 1024
def oSA : Nat := 1152
def oSA4 : Nat := 1408
def oSB : Nat := 1216
def oSS : Nat := 2048
/-- Polynomial `j`. -/
def oP (j : Nat) : Nat := 4096 + 1024 * j

/-- `Â[r, s]`, entry `e = rℓ + s`. -/
abbrev aP (e : Nat) : Ptr := sc (oP e)
/-- `s₁ ‖ s₂`, entry `r`. -/
abbrev sP (p : Params) (r : Nat) : Ptr := sc (oP (p.k * p.ℓ + r))
abbrev tP (p : Params) : Ptr := sc (oP (p.k * p.ℓ + p.ℓ + p.k))

/-- The eight KiB of scratch of the samplers of several polynomials follow the live polynomials. -/
def oR4 (p : Params) : Nat := oP (p.k*p.ℓ+p.ℓ+p.k+1)

/-- The length of a packed polynomial of `s₁` or `s₂`, `32 · bitlen (2η)`. -/
def lenS (p : Params) : Nat := 32 * bitlen (2 * p.η)
/-- Where `t₀` starts in `sk`. -/
def oT0 (p : Params) : Nat := 128 + lenS p * (p.ℓ + p.k)

/-! ## The pieces -/

/-- `(ρ, ρ′, K) = H(ξ ‖ k ‖ ℓ, 128)`, `ρ` to the seed of `RejNTTPoly`, and
`ρ′ ‖ 0` to that of `RejBoundedPoly`. -/
def seedsWith (p : Params) (via : Bool := false) : Prog isa :=
  .seq (.block (setB (sc oKL) p.k ++ setB (sc (oKL + 1)) p.ℓ))
    (.seq (shake256With c [⟨.x25, 0, 32⟩, ⟨.x28, oKL, 2⟩] [⟨.x28, oHX, 128⟩] via)
      (.block (copy32 .x28 oHX .x28 oSA ++ copy32 .x28 (oHX + 32) .x28 oSB ++
        copy32 .x28 (oHX + 64) .x28 (oSB + 32) ++ setB (sc (oSB + 65)) 0)))

/-- `Â[e / ℓ, e % ℓ] = RejNTTPoly(ρ ‖ e % ℓ ‖ e / ℓ)`. -/
def expA (P : Prims) (p : Params) (e : Nat) (via : Bool := false) : Prog isa :=
  .seq (.block (setB (sc (oSA + 32)) (e % p.ℓ) ++ setB (sc (oSA + 33)) (e / p.ℓ)))
    (sampled (rejNttAt P (sc oSS) (sc oSA) (aP e) via) (aP e))

/-- Copy rho to one 34-byte seed, allowing the unaligned seed stride. -/
def copySeed (j : Nat) : List Instr :=
  lea .x10 .x28 (oSA4+34*j) ++ Impl.MlKem.AArch64.copy32 .x28 oSA .x10 0

/-- Entries `3g`, `3g + 1` and `3g + 2` of `Â`, with the sampler's working space at `r4`. -/
def expA3 (P : Prims) (p : Params) (g : Nat) (via : Bool := false) (r4 : Nat := oR4 p) : Prog isa :=
  .seq (setIdx3 p.ℓ (3*g))
    (.seq (rej3At P (sc r4) (sc oSA4) (aP (3*g)) via)
      (.seq (.block and24) (mask3 (aP (3*g)))))

/-- `Â`, three entries at a time (with their sampler's working space at `r4`), and the entries left
one at a time. -/
def expAll (P : Prims) (p : Params) (via : Bool := false) (r4 : Nat := oR4 p) : Prog isa :=
  .seq (.block ((List.range 3).flatMap copySeed)) (.seq (seqR (expA3 P p (via := via) (r4 := r4)) 0 (p.k*p.ℓ/3))
    (seqR (expA P p (via := via)) (3*(p.k*p.ℓ/3)) (p.k*p.ℓ%3)))

/-- `ρ` to `pk` and `sk`, and `K` to `sk`. -/
def copies : List Instr :=
  copy32 .x28 oHX .x26 0 ++ copy32 .x28 oHX .x27 0 ++ copy32 .x28 (oHX + 96) .x27 32

/-- `tr = H(pk, 64)` to `sk`. -/
def trHashWith (p : Params) (via : Bool := false) : Prog isa :=
  shake256With c [⟨.x26, 0, p.pkLen⟩] [⟨.x27, 64, 64⟩] via

end VG.Impl.MlDsa.AArch64.KeyGen
