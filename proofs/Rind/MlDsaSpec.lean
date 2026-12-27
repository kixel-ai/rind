-- Copyright (c) Individual contributors.
-- SPDX-License-Identifier: Apache-2.0 OR BSD-3-Clause

module
public import Rind.Exec.Sha3
@[expose] public section

open rind.exec

/-!
# Pure ML-DSA over byte strings (FIPS 204)

Adapted from verified-garbage's ML-DSA transcription. The XOFs here are
Rind's SHAKE functions, proved equivalent to SymCrypt in `Rind.Sha3`.
`Rind.VgMlDsa` checks agreement separately. The spec server exercises
Algorithms 6–8 on ACVP and Wycheproof vectors.

A polynomial is a vector indexed by degree. Matrix rows and polynomial
vectors are lists. Appendix C bounds the signing loop in iterations and
the three samplers in XOF bytes. A sampler that overruns its bound returns
`none`, distinct from signing running out of iterations with `some none` and
from verification rejecting a signature with `some false`.
-/

namespace rind.spec.mldsa

/-! ## Constants and parameter sets (§2.3, §4) -/

/-- `n = 256`, the degree of the polynomials of `R` and `R_q`. -/
abbrev n : Nat := 256

/-- The prime `q = 8380417 = 2²³ - 2¹³ + 1` (Table 1). -/
abbrev q : Nat := 8380417

/-- `ℤ_q`. -/
abbrev Zq := Fin q

/-- An element of `R_q` (its coefficients, `w[i] = wᵢ`) or of `T_q` (§2.5). -/
abbrev Poly := Vector Zq n

/-- An element of `R`: a polynomial with integer coefficients. -/
abbrev IPoly := Vector Int n

/-- The integer `x mod q` as an element of `ℤ_q` (§2.4.1). -/
def ofInt (x : Int) : Zq := Fin.ofNat q (x % (q : Int)).toNat

/-- A polynomial of `R` as one of `R_q`, coefficientwise (§2.4.1). -/
def toRq (w : IPoly) : Poly := w.map ofInt

/-- `d = 13`, the number of bits dropped from `t` (Table 1). -/
abbrev d : Nat := 13

/-- `ζ = 1753`, a 512th root of unity in `ℤ_q` (Table 1, §2.5). -/
def ζ : Zq := 1753

/-- `bitlen a`, for a positive integer `a`. -/
def bitlen (a : Nat) : Nat := Nat.log2 a + 1

/-- A parameter set (Table 1). -/
structure Params where
  k : Nat
  ℓ : Nat
  η : Nat
  τ : Nat
  lam : Nat
  γ₁ : Nat
  γ₂ : Nat
  ω : Nat

/-- ML-DSA-44 (Table 1). -/
def mlDsa44 : Params :=
  { k := 4, ℓ := 4, η := 2, τ := 39, lam := 128, γ₁ := 2 ^ 17, γ₂ := (q - 1) / 88, ω := 80 }

/-- ML-DSA-65 (Table 1). -/
def mlDsa65 : Params :=
  { k := 6, ℓ := 5, η := 4, τ := 49, lam := 192, γ₁ := 2 ^ 19, γ₂ := (q - 1) / 32, ω := 55 }

/-- ML-DSA-87 (Table 1). -/
def mlDsa87 : Params :=
  { k := 8, ℓ := 7, η := 2, τ := 60, lam := 256, γ₁ := 2 ^ 19, γ₂ := (q - 1) / 32, ω := 75 }

/-- `β = τ · η` (Table 1). -/
def Params.β (p : Params) : Nat := p.τ * p.η

/-- The length of the commitment hash `c̃`, `λ/4` bytes (Algorithm 7,
line 15). -/
def Params.ctildeLen (p : Params) : Nat := p.lam / 4

/-- The length of a public key, `32 + 32k(bitlen (q - 1) - d)` bytes
(Algorithm 22). -/
def Params.pkLen (p : Params) : Nat := 32 + 32 * p.k * (bitlen (q - 1) - d)

/-- The length of a private key, `32 + 32 + 64 + 32((ℓ + k) bitlen (2η) + dk)`
bytes (Algorithm 24). -/
def Params.skLen (p : Params) : Nat :=
  32 + 32 + 64 + 32 * ((p.ℓ + p.k) * bitlen (2 * p.η) + d * p.k)

/-- The length of a signature, `λ/4 + ℓ · 32 (1 + bitlen (γ₁ - 1)) + ω + k`
bytes (Algorithm 26). -/
def Params.sigLen (p : Params) : Nat :=
  p.ctildeLen + p.ℓ * 32 * (1 + bitlen (p.γ₁ - 1)) + p.ω + p.k

/-- Bounds on the loops of Appendix C. -/
structure Bounds where
  sign : Nat
  rejBounded : Nat
  rejNTT : Nat
  ball : Nat

/-- The least bounds an implementation may put on the loops (Appendix C, Table 3). -/
def minBounds : Bounds := { sign := 814, rejBounded := 481, rejNTT := 894, ball := 221 }

/-! ## Cryptographic functions (§3.7) -/

/-- `H(s, ℓ)`: the first `ℓ` bytes of SHAKE256 of `s` (§3.7). -/
def H (s : List Byte) (ℓ : Nat) : List Byte := shake256 s ℓ

/-- `G(s, ℓ)`: the first `ℓ` bytes of SHAKE128 of `s` (§3.7). -/
def G (s : List Byte) (ℓ : Nat) : List Byte := shake128 s ℓ

/-! ## Modular reduction and norms (§2.3) -/

/-- `m mod± α`, for a positive integer `α`. -/
def modPm (m : Int) (α : Nat) : Int :=
  let r := m % (α : Int)
  if r > (α / 2 : Nat) then r - α else r

/-- `‖w‖∞` for `w ∈ ℤ_q`: `|w mod± q|` (§2.3). -/
def normZq (w : Zq) : Nat := (modPm w.val q).natAbs

/-- `‖w‖∞` for a vector of `R_q^m`. -/
def normRq (v : List Poly) : Nat := (v.flatMap fun w => w.toList.map normZq).foldl max 0

/-- `‖w‖∞` for a vector of `R^m`. -/
def normR (v : List IPoly) : Nat := (v.flatMap fun w => w.toList.map Int.natAbs).foldl max 0

/-! ## Conversion between data types (§7.1) -/

/-- Algorithm 9, `IntegerToBits(x, α)`. -/
def integerToBits (x α : Nat) : List Bool := (List.range α).map fun i => decide (x / 2 ^ i % 2 = 1)

/-- Algorithm 10, `BitsToInteger(y, α)`, for the `α` bits `y`. -/
def bitsToInteger (y : List Bool) : Nat := y.foldr (fun b x => 2 * x + b.toNat) 0

/-- Algorithm 11, `IntegerToBytes(x, α)`. -/
def integerToBytes (x α : Nat) : List Byte := (List.range α).map fun i => BitVec.ofNat 8 (x / 256 ^ i)

/-- Algorithm 12, `BitsToBytes(y)`, for a bit string `y` of length `α`. -/
def bitsToBytes (y : Array Bool) : List Byte :=
  (List.range ((y.size + 7) / 8)).map fun i =>
    BitVec.ofNat 8 ((List.range 8).map fun j => (y.getD (8 * i + j) false).toNat * 2 ^ j).sum

/-- Algorithm 13, `BytesToBits(z)`. -/
def bytesToBits (z : List Byte) : Array Bool :=
  (z.flatMap fun c => (List.range 8).map fun j => decide (c.toNat / 2 ^ j % 2 = 1)).toArray

/-- Algorithm 14, `CoeffFromThreeBytes(b₀, b₁, b₂)`. -/
def coeffFromThreeBytes (b₀ b₁ b₂ : Byte) : Option Zq :=
  let b₂' := if b₂.toNat > 127 then b₂.toNat - 128 else b₂.toNat
  let z := 2 ^ 16 * b₂' + 2 ^ 8 * b₁.toNat + b₀.toNat
  if h : z < q then some ⟨z, h⟩ else none

/-- Algorithm 15, `CoeffFromHalfByte(b)`, for `η ∈ {2, 4}` and `b < 16`. -/
def coeffFromHalfByte (η b : Nat) : Option Int :=
  if η = 2 ∧ b < 15 then some (2 - (b % 5 : Nat))
  else if η = 4 ∧ b < 9 then some (4 - b)
  else none

/-- Algorithm 16, `SimpleBitPack(w, b)`, for `w` with coefficients in `[0, b]`. -/
def simpleBitPack (w : Vector Nat n) (b : Nat) : List Byte :=
  bitsToBytes (w.toList.flatMap fun wi => integerToBits wi (bitlen b)).toArray

/-- Algorithm 17, `BitPack(w, a, b)`, for `w` with coefficients in `[-a, b]`. -/
def bitPack (w : IPoly) (a b : Nat) : List Byte :=
  bitsToBytes (w.toList.flatMap fun wi => integerToBits ((b : Int) - wi).toNat (bitlen (a + b))).toArray

/-- Algorithm 18, `SimpleBitUnpack(v, b)`, for `v` of `32 · bitlen b` bytes. -/
def simpleBitUnpack (v : List Byte) (b : Nat) : Vector Nat n :=
  let c := bitlen b
  let z := bytesToBits v
  Vector.ofFn fun i => bitsToInteger ((List.range c).map fun j => z.getD (i.val * c + j) false)

/-- Algorithm 19, `BitUnpack(v, a, b)`, for `v` of `32 · bitlen (a + b)` bytes. -/
def bitUnpack (v : List Byte) (a b : Nat) : IPoly :=
  let c := bitlen (a + b)
  let z := bytesToBits v
  Vector.ofFn fun i =>
    (b : Int) - bitsToInteger ((List.range c).map fun j => z.getD (i.val * c + j) false)

/-- Algorithm 20, `HintBitPack(h)`, for a hint `h` of `R_2^k` with at most `ω` nonzero coefficients in all. -/
def hintBitPack (ω k : Nat) (h : List (Vector Bool n)) : List Byte := Id.run do
  let mut y : Array Byte := Array.replicate (ω + k) 0
  let mut index := 0
  for i in List.range k do
    for j in List.range n do
      if (h.getD i (Vector.replicate n false))[j]! then
        y := y.set! index (BitVec.ofNat 8 j)
        index := index + 1
    y := y.set! (ω + i) (BitVec.ofNat 8 index)
  return y.toList

/-- Algorithm 21, `HintBitUnpack(y)`, for `y` of `ω + k` bytes. -/
def hintBitUnpack (ω k : Nat) (y : List Byte) : Option (List (Vector Bool n)) := Id.run do
  let y := y.toArray
  let mut h : Array (Vector Bool n) := Array.replicate k (Vector.replicate n false)
  let mut index := 0
  for i in List.range k do
    let bound := (y.getD (ω + i) 0).toNat
    if bound < index ∨ bound > ω then return none
    let first := index
    -- `while Index < y[ω + i]`: `y[ω + i] - Index` iterations.
    for _ in List.range (bound - index) do
      if index > first then
        if (y.getD (index - 1) 0).toNat ≥ (y.getD index 0).toNat then return none
      h := h.set! i ((h.getD i (Vector.replicate n false)).set! (y.getD index 0).toNat true)
      index := index + 1
  for i in List.range' index (ω - index) do
    if y.getD i 0 ≠ 0 then return none
  return some h.toList

/-! ## Encodings of keys and signatures (§7.2) -/

/-- `2^(bitlen (q - 1) - d) - 1`, the bound on the coefficients of `t₁`
(Algorithm 22). -/
def t1Max : Nat := 2 ^ (bitlen (q - 1) - d) - 1

/-- Algorithm 22, `pkEncode(ρ, t₁)`: `ρ` followed by the
`SimpleBitPack(t₁[i], 2^(bitlen (q - 1) - d) - 1)`. -/
def pkEncode (ρ : List Byte) (t₁ : List (Vector Nat n)) : List Byte :=
  ρ ++ t₁.flatMap fun t => simpleBitPack t t1Max

/-- Algorithm 23, `pkDecode(pk)`. -/
def pkDecode (p : Params) (pk : List Byte) : List Byte × List (Vector Nat n) :=
  let len := 32 * (bitlen (q - 1) - d)
  (pk.take 32, (List.range p.k).map fun i => simpleBitUnpack ((pk.drop (32 + len * i)).take len) t1Max)

/-- Algorithm 24, `skEncode(ρ, K, tr, s₁, s₂, t₀)`. -/
def skEncode (p : Params) (ρ K tr : List Byte) (s₁ s₂ t₀ : List IPoly) : List Byte :=
  ρ ++ K ++ tr ++ s₁.flatMap (bitPack · p.η p.η) ++ s₂.flatMap (bitPack · p.η p.η) ++
    t₀.flatMap (bitPack · (2 ^ (d - 1) - 1) (2 ^ (d - 1)))

/-- The pieces `B[o + len · i : o + len · (i + 1)]` of `B`, for `i < m`. -/
def pieces (B : List Byte) (o len m : Nat) : List (List Byte) :=
  (List.range m).map fun i => (B.drop (o + len * i)).take len

/-- Algorithm 25, `skDecode(sk)`. -/
def skDecode (p : Params) (sk : List Byte) :
    List Byte × List Byte × List Byte × List IPoly × List IPoly × List IPoly :=
  let lenS := 32 * bitlen (2 * p.η)
  let oS₂ := 128 + lenS * p.ℓ
  let oT₀ := oS₂ + lenS * p.k
  (sk.take 32, (sk.drop 32).take 32, (sk.drop 64).take 64,
    (pieces sk 128 lenS p.ℓ).map (bitUnpack · p.η p.η),
    (pieces sk oS₂ lenS p.k).map (bitUnpack · p.η p.η),
    (pieces sk oT₀ (32 * d) p.k).map (bitUnpack · (2 ^ (d - 1) - 1) (2 ^ (d - 1))))

/-- Algorithm 26, `sigEncode(c̃, z, h)`: `c̃`, then the `BitPack(z[i], γ₁ - 1, γ₁)`,
then `HintBitPack(h)`. -/
def sigEncode (p : Params) (ctilde : List Byte) (z : List IPoly) (h : List (Vector Bool n)) :
    List Byte :=
  ctilde ++ z.flatMap (bitPack · (p.γ₁ - 1) p.γ₁) ++ hintBitPack p.ω p.k h

/-- Algorithm 27, `sigDecode(σ)`. -/
def sigDecode (p : Params) (σ : List Byte) :
    List Byte × List IPoly × Option (List (Vector Bool n)) :=
  let lenZ := 32 * (1 + bitlen (p.γ₁ - 1))
  (σ.take p.ctildeLen,
    (pieces σ p.ctildeLen lenZ p.ℓ).map (bitUnpack · (p.γ₁ - 1) p.γ₁),
    hintBitUnpack p.ω p.k ((σ.drop (p.ctildeLen + lenZ * p.ℓ)).take (p.ω + p.k)))

/-- Algorithm 28, `w1Encode(w₁)`: the `SimpleBitPack(w₁[i], (q - 1)/(2γ₂) - 1)`,
concatenated. -/
def w1Encode (p : Params) (w₁ : List (Vector Nat n)) : List Byte :=
  w₁.flatMap fun w => simpleBitPack w ((q - 1) / (2 * p.γ₂) - 1)

/-! ## Pseudorandom sampling (§7.3) -/

/-- Lines 6–13 of Algorithm 29, `SampleInBall`, from index `i` on, with `c` so far, the sign bits `h` and the bytes `out` still to squeeze from `H`. -/
def ballLoop (τ : Nat) (h : Array Bool) : IPoly → Nat → List Byte → Option IPoly
  | c, i, [] => if i ≥ n then some c else none
  | c, i, j :: out =>
    if i ≥ n then some c
    else if j.toNat > i then ballLoop τ h c i out
    else
      ballLoop τ h ((c.set! i c[j.toNat]!).set! j.toNat (if h.getD (i + τ - 256) false then -1 else 1))
        (i + 1) out

/-- Algorithm 29, `SampleInBall(ρ)`, for `τ ≤ 64`, drawing at most `bound` bytes of output from `H` (Appendix C). -/
def sampleInBall (τ bound : Nat) (ρ : List Byte) : Option IPoly :=
  let out := H ρ bound
  if out.length < 8 then none else
  ballLoop τ (bytesToBits (out.take 8)) (Vector.replicate n 0) (256 - τ) (out.drop 8)

/-- Lines 4–10 of Algorithm 30, `RejNTTPoly`, from the coefficients `a` sampled so far (`j = |a|`), taking the 3-byte arrays `s` of the loop's iterations from the XOF output `out`. -/
def rejNTTLoop : List Zq → List Byte → Option (List Zq)
  | a, s₀ :: s₁ :: s₂ :: out =>
    if a.length ≥ n then some a
    else rejNTTLoop (match coeffFromThreeBytes s₀ s₁ s₂ with
      | some c => a ++ [c]
      | none => a) out
  | a, _ => if a.length ≥ n then some a else none

/-- Algorithm 30, `RejNTTPoly(ρ)`, for a 34-byte `ρ`, drawing at most `bound` bytes of output from `G` (Appendix C). -/
def rejNTTPoly (bound : Nat) (ρ : List Byte) : Option Poly :=
  (rejNTTLoop [] (G ρ bound)).map fun a => Vector.ofFn fun i => a.getD i.val 0

/-- Lines 4–16 of Algorithm 31, `RejBoundedPoly`, from the coefficients `a` sampled so far (`j = |a|`), taking the byte `z` of each iteration from the XOF output `out`. -/
def rejBoundedLoop (η : Nat) : List Int → List Byte → Option (List Int)
  | a, [] => if a.length ≥ n then some a else none
  | a, z :: out =>
    if a.length ≥ n then some a
    else
      let a := match coeffFromHalfByte η (z.toNat % 16) with
        | some z₀ => a ++ [z₀]
        | none => a
      let a := match coeffFromHalfByte η (z.toNat / 16) with
        | some z₁ => if a.length < n then a ++ [z₁] else a
        | none => a
      rejBoundedLoop η a out

/-- Algorithm 31, `RejBoundedPoly(ρ)`, for a 66-byte `ρ`, drawing at most `bound` bytes of output from `H` (Appendix C). -/
def rejBoundedPoly (η bound : Nat) (ρ : List Byte) : Option IPoly :=
  (rejBoundedLoop η [] (H ρ bound)).map fun a => Vector.ofFn fun i => a.getD i.val 0

/-- Algorithm 32, `ExpandA(ρ)`. -/
def expandA (p : Params) (b : Bounds) (ρ : List Byte) : Option (List (List Poly)) :=
  (List.range p.k).mapM fun r => (List.range p.ℓ).mapM fun s =>
    rejNTTPoly b.rejNTT (ρ ++ integerToBytes s 1 ++ integerToBytes r 1)

/-- Algorithm 33, `ExpandS(ρ)`. -/
def expandS (p : Params) (b : Bounds) (ρ : List Byte) : Option (List IPoly × List IPoly) := do
  let s₁ ← (List.range p.ℓ).mapM fun r =>
    rejBoundedPoly p.η b.rejBounded (ρ ++ integerToBytes r 2)
  let s₂ ← (List.range p.k).mapM fun r =>
    rejBoundedPoly p.η b.rejBounded (ρ ++ integerToBytes (r + p.ℓ) 2)
  return (s₁, s₂)

/-- Algorithm 34, `ExpandMask(ρ, μ)`. -/
def expandMask (p : Params) (ρ : List Byte) (μ : Nat) : List IPoly :=
  let c := 1 + bitlen (p.γ₁ - 1)
  (List.range p.ℓ).map fun r => bitUnpack (H (ρ ++ integerToBytes (μ + r) 2) (32 * c)) (p.γ₁ - 1) p.γ₁

/-! ## High-order and low-order bits and hints (§7.4) -/

/-- Algorithm 35, `Power2Round(r)`: `r₀ = r⁺ mod± 2ᵈ` and `r₁ = (r⁺ - r₀)/2ᵈ`,
for `r⁺ = r mod q`. -/
def power2Round (r : Zq) : Int × Int :=
  let r₀ := modPm r.val (2 ^ d)
  ((r.val - r₀) / 2 ^ d, r₀)

/-- Algorithm 36, `Decompose(r)`. -/
def decompose (γ₂ : Nat) (r : Zq) : Int × Int :=
  let r₀ := modPm r.val (2 * γ₂)
  if (r.val : Int) - r₀ = q - 1 then (0, r₀ - 1)
  else ((r.val - r₀) / (2 * γ₂ : Nat), r₀)

/-- Algorithm 37, `HighBits(r)`: `r₁` of `Decompose(r)`. -/
def highBits (γ₂ : Nat) (r : Zq) : Int := (decompose γ₂ r).1

/-- Algorithm 38, `LowBits(r)`: `r₀` of `Decompose(r)`. -/
def lowBits (γ₂ : Nat) (r : Zq) : Int := (decompose γ₂ r).2

/-- Algorithm 39, `MakeHint(z, r)`: whether `HighBits(r) ≠ HighBits(r + z)`. -/
def makeHint (γ₂ : Nat) (z r : Zq) : Bool := highBits γ₂ r ≠ highBits γ₂ (r + z)

/-- Algorithm 40, `UseHint(h, r)`. -/
def useHint (γ₂ : Nat) (h : Bool) (r : Zq) : Int :=
  let m := (q - 1) / (2 * γ₂)
  let (r₁, r₀) := decompose γ₂ r
  if h ∧ r₀ > 0 then (r₁ + 1) % (m : Int)
  else if h ∧ r₀ ≤ 0 then (r₁ - 1) % (m : Int)
  else r₁

/-! ## NTT and NTT⁻¹ (§7.5) -/

/-- Algorithm 43, `BitRev8(m)`: `m₇ + 2m₆ + 4m₅ + ⋯ + 128m₀` for
`m = m₀ + 2m₁ + ⋯ + 128m₇`. -/
def bitRev8 (m : Nat) : Nat := ((List.range 8).map fun i => m / 2 ^ i % 2 * 2 ^ (7 - i)).sum

/-- `zetas[m] = ζ^BitRev8(m) mod q` (§7.5, Appendix B). -/
def zetas (m : Nat) : Zq := ζ ^ bitRev8 m

/-- Algorithm 41, `NTT(w)`. -/
def ntt (w : Poly) : Poly := Id.run do
  let mut w := w
  let mut m := 0
  -- while (len ≥ 1), len ← 128, then ⌊len/2⌋
  for len in [128, 64, 32, 16, 8, 4, 2, 1] do
    -- while (start < 256), start ← 0, then start + 2·len
    for start in List.range' 0 (n / (2 * len)) (2 * len) do
      m := m + 1
      let z := zetas m
      for j in List.range' start len do
        let t := z * w[j + len]!
        w := w.set! (j + len) (w[j]! - t)
        w := w.set! j (w[j]! + t)
  return w

/-- Algorithm 42, `NTT⁻¹(ŵ)`. -/
def nttInv (w : Poly) : Poly := Id.run do
  let mut w := w
  let mut m := 256
  -- while (len < 256), len ← 1, then 2·len
  for len in [1, 2, 4, 8, 16, 32, 64, 128] do
    -- while (start < 256), start ← 0, then start + 2·len
    for start in List.range' 0 (n / (2 * len)) (2 * len) do
      m := m - 1
      let z := -zetas m
      for j in List.range' start len do
        let t := w[j]!
        w := w.set! j (t + w[j + len]!)
        w := w.set! (j + len) (t - w[j + len]!)
        w := w.set! (j + len) (z * w[j + len]!)
  -- multiply every coefficient by f = 8347681 = 256⁻¹ mod q
  return w.map (· * 8347681)

/-! ## Arithmetic under NTT (§7.6) -/

/-- Algorithm 44, `AddNTT(â, b̂)`, and addition in `R_q` (both are
coefficientwise). -/
def add (a b : Poly) : Poly := Vector.zipWith (· + ·) a b

/-- Subtraction in `T_q` or `R_q`, coefficientwise. -/
def sub (a b : Poly) : Poly := Vector.zipWith (· - ·) a b

/-- Negation in `R_q`, coefficientwise. -/
def neg (a : Poly) : Poly := a.map (- ·)

/-- Algorithm 45, `MultiplyNTT(â, b̂)`: `ĉ[i] ← â[i] · b̂[i]`. -/
def multiplyNTT (a b : Poly) : Poly := Vector.zipWith (· * ·) a b

/-- Algorithm 46, `AddVectorNTT(v̂, ŵ)`, and the sum of vectors of `R_q^m`. -/
def addVec (v w : List Poly) : List Poly := List.zipWith add v w

/-- The difference of vectors of `T_q^m` or `R_q^m`. -/
def subVec (v w : List Poly) : List Poly := List.zipWith sub v w

/-- Algorithm 47, `ScalarVectorNTT(ĉ, v̂)`: `ŵ[i] ← MultiplyNTT(ĉ, v̂[i])`. -/
def scalarVectorNTT (c : Poly) (v : List Poly) : List Poly := v.map (multiplyNTT c)

/-- The zero of `T_q`. -/
def zero : Poly := Vector.replicate n 0

/-- Algorithm 48, `MatrixVectorNTT(M̂, v̂)`. -/
def matrixVectorNTT (M : List (List Poly)) (v : List Poly) : List Poly :=
  M.map fun row => (List.zipWith multiplyNTT row v).foldl add zero

/-! ## ML-DSA key generation, signing and verification (§6) -/

/-- Algorithm 6, `ML-DSA.KeyGen_internal(ξ)`. -/
def keyGenInternal (p : Params) (b : Bounds) (ξ : List Byte) :
    Option (List Byte × List Byte) := do
  let hξ := H (ξ ++ integerToBytes p.k 1 ++ integerToBytes p.ℓ 1) 128
  let ρ := hξ.take 32
  let ρ' := (hξ.drop 32).take 64
  let K := (hξ.drop 96).take 32
  let Â ← expandA p b ρ
  let (s₁, s₂) ← expandS p b ρ'
  let ŝ₁ := s₁.map fun s => ntt (toRq s)
  let t := addVec ((matrixVectorNTT Â ŝ₁).map nttInv) (s₂.map toRq)
  let t₁ := t.map fun ti => ti.map fun c => (power2Round c).1.toNat
  let t₀ := t.map fun ti => ti.map fun c => (power2Round c).2
  let pk := pkEncode ρ t₁
  let tr := H pk 64
  let sk := skEncode p ρ K tr s₁ s₂ t₀
  return (pk, sk)

/-- The public key hash `tr` in a private key: `sk[64 : 128]` (Algorithm 25). -/
def skTr (sk : List Byte) : List Byte := (sk.drop 64).take 64

/-- The message representative `μ ← H(BytesToBits(tr) ‖ M′, 64)` (Algorithm 7, line 6, and Algorithm 8, line 7). -/
def messageRep (tr M' : List Byte) : List Byte := H (tr ++ M') 64

/-- Lines 11–15 of Algorithm 7. -/
def signCommit (p : Params) (Â : List (List Poly)) (μ ρ'' : List Byte) (κ : Nat) :
    List IPoly × List Poly × List Byte :=
  let y := expandMask p ρ'' κ
  let w := (matrixVectorNTT Â (y.map fun yi => ntt (toRq yi))).map nttInv
  let w₁ := w.map fun wi => wi.map fun c => (highBits p.γ₂ c).toNat
  (y, w, H (μ ++ w1Encode p w₁) p.ctildeLen)

/-- Lines 11–30 of Algorithm 7. -/
def signIteration (p : Params) (b : Bounds) (Â : List (List Poly)) (ŝ₁ ŝ₂ t₀Hat : List Poly)
    (μ ρ'' : List Byte) (κ : Nat) :
    Option (List Byte × Option (List Poly × List (Vector Bool n))) := do
  let (y, w, ctilde) := signCommit p Â μ ρ'' κ
  let c ← sampleInBall p.τ b.ball ctilde
  let ĉ := ntt (toRq c)
  let cs₁ := ŝ₁.map fun s => nttInv (multiplyNTT ĉ s)
  let cs₂ := ŝ₂.map fun s => nttInv (multiplyNTT ĉ s)
  let z := addVec (y.map toRq) cs₁
  let r₀ := (subVec w cs₂).map fun ri => ri.map (lowBits p.γ₂)
  if normRq z ≥ p.γ₁ - p.β ∨ normR r₀ ≥ p.γ₂ - p.β then return (ctilde, none)
  let ct₀ := t₀Hat.map fun t => nttInv (multiplyNTT ĉ t)
  let h := List.zipWith (fun u v => Vector.zipWith (makeHint p.γ₂) u v)
    (ct₀.map neg) (addVec (subVec w cs₂) ct₀)
  let ones := (h.map fun hi => (hi.toList.filter id).length).sum
  if normRq ct₀ ≥ p.γ₂ ∨ ones > p.ω then return (ctilde, none)
  return (ctilde, some (z, h))

/-- Lines 10–32 of Algorithm 7, the rejection sampling loop, from the counter `κ`, for at most `iters` more
iterations (Appendix C): `some none` when every one of them rejects, and `none` when a sampler overruns `b`. -/
def signLoop (p : Params) (b : Bounds) (Â : List (List Poly)) (ŝ₁ ŝ₂ t₀Hat : List Poly)
    (μ ρ'' : List Byte) : (iters κ : Nat) → Option (Option (List Byte × List Poly × List (Vector Bool n)))
  | 0, _ => some none
  | iters + 1, κ => do
    match ← signIteration p b Â ŝ₁ ŝ₂ t₀Hat μ ρ'' κ with
    | (ctilde, some (z, h)) => return some (ctilde, z, h)
    | (_, none) => signLoop p b Â ŝ₁ ŝ₂ t₀Hat μ ρ'' iters (κ + p.ℓ)

/-- Algorithm 7, `ML-DSA.Sign_internal(sk, M′, rnd)`, with the message representative `μ` given (line 6 "may optionally be computed in a different cryptographic module"). It is `some none` when each of the `b.sign` iterations rejects, where
Appendix C has an implementation return an error, and `none` when a sampler overruns `b`. -/
def signMu (p : Params) (b : Bounds) (sk μ rnd : List Byte) : Option (Option (List Byte)) := do
  let (ρ, K, _tr, s₁, s₂, t₀) := skDecode p sk
  let ŝ₁ := s₁.map fun s => ntt (toRq s)
  let ŝ₂ := s₂.map fun s => ntt (toRq s)
  let t₀Hat := t₀.map fun t => ntt (toRq t)
  let Â ← expandA p b ρ
  let ρ'' := H (K ++ rnd ++ μ) 64
  let sig ← signLoop p b Â ŝ₁ ŝ₂ t₀Hat μ ρ'' b.sign 0
  return sig.map fun (ctilde, z, h) => sigEncode p ctilde (z.map fun zi => zi.map fun c => modPm c.val q) h

/-- Algorithm 7, `ML-DSA.Sign_internal(sk, M′, rnd)`, as `signMu`. -/
def signInternal (p : Params) (b : Bounds) (sk M' rnd : List Byte) : Option (Option (List Byte)) :=
  signMu p b sk (messageRep (skTr sk) M') rnd

/-- Algorithm 8, `ML-DSA.Verify_internal(pk, M′, σ)`, with the message representative `μ` given (line 7 "may optionally be computed in a different cryptographic module"). -/
def verifyMu (p : Params) (b : Bounds) (pk μ σ : List Byte) : Option Bool := do
  let (ρ, t₁) := pkDecode p pk
  let (ctilde, z, h) := sigDecode p σ
  let some h := h | return false
  let Â ← expandA p b ρ
  let c ← sampleInBall p.τ b.ball ctilde
  let ĉ := ntt (toRq c)
  let zHat := z.map fun zi => ntt (toRq zi)
  let t₁Hat := t₁.map fun ti => ntt (ti.map fun c => ofInt (c * 2 ^ d : Nat))
  let w'Approx := (subVec (matrixVectorNTT Â zHat) (scalarVectorNTT ĉ t₁Hat)).map nttInv
  let w'₁ := List.zipWith (fun hi wi => Vector.zipWith (fun hj wj => (useHint p.γ₂ hj wj).toNat) hi wi)
    h w'Approx
  let ctilde' := H (μ ++ w1Encode p w'₁) p.ctildeLen
  return decide (normR z < p.γ₁ - p.β) && ctilde == ctilde'

/-- The public key hash `tr ← H(pk, 64)` (Algorithm 6, line 9, and
Algorithm 8, line 6). -/
def pkTr (pk : List Byte) : List Byte := H pk 64

/-- Algorithm 8, `ML-DSA.Verify_internal(pk, M′, σ)`. -/
def verifyInternal (p : Params) (b : Bounds) (pk M' σ : List Byte) : Option Bool :=
  verifyMu p b pk (messageRep (pkTr pk) M') σ

/-- Pure ML-DSA message framing, FIPS 204 Algorithms 2 and 3. The context
length occupies one byte, so reject overflow before encoding it. -/
def formatPure (ctx msg : List (BitVec 8)) : Option (List (BitVec 8)) :=
  if ctx.length ≤ 255 then some (0 :: BitVec.ofNat 8 ctx.length :: (ctx ++ msg))
  else none

end rind.spec.mldsa
