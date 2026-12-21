module

public import VerifiedGarbage.Impl.MlKem.AArch64.Kem16

/-! # ML-KEM with the noise's PRF outputs in the matrix's idle Keccak lanes

The 16-bit encapsulation and `Kem16.decaps`, with the outputs of `PRF₂` (the noise
of the encryption) computed in Keccak states the matrix leaves idle, rather than
in permutations of their own after it:

* the third state of the `vg_keccak_f1600_x3` calls of the pairs after
  those hashing `ek` (`z ‖ c`): each main squeeze computes `PRF₂(r, N)` from a
  fresh third state (`slotPrf`), and copies its first 128 bytes to buffer `N`;
* the second state of the singleton (`lastP`), which `Paired.lastSample`
  spends on the same stream as the first: each of its three main squeezes
  computes `PRF₂(r, N)` there (`reinitB`), whose 168-byte squeeze lands in
  buffer `N`.

`r` must be known before these pairs: encapsulation computes `G(m ‖ H(ek))`
right after the pairs hashing `ek` (`gAt`), decapsulation before the matrix
as before. The buffers (`bufOff`), 168 bytes apart, are in `TP` and `PP`,
which nothing uses until the rows of `u`. After the matrix, `noiseP` samples
`SamplePolyCBD₂` of each buffer into its polynomial (and transforms `ŷ`), and
`PRF₂` with its own permutation computes the outputs no lane took; `v` takes
`e₂` from `EP` when a lane computed it.

Key generation (`keyGen`) computes `PRF₂(σ, N)` for the first six noise
polynomials the same way, in the third state of the matrix's first two pairs,
which absorb no block of `ek` (`Kem16.hashedBy`): its noise (`kgPre`) then
runs after them, from their buffers in `KG.TP`, before the first row of `t̂`.
-/

@[expose] public section
namespace VG.Impl.MlKem.AArch64.Kem16P
open VG VG.AArch64 VG.Impl.MlKem.AArch64 VG.Impl.MlKem.AArch64.KEM
open VG.Impl.MlKem.AArch64.Kem16
open VG.Impl.MlKem.AArch64.Noise (noiseOff)
open VG.Impl.MlKem.AArch64.Ntt16.Readonly (nttAtWithW nttInvAtWithW)

/-- The number of PRF outputs the encryption needs: `ŷ`, `e₁` and `e₂`. -/
def prfs (L : KemLay) : Nat := 2 * L.k + 1

/-- The pairs of the matrix. -/
def pairs (L : KemLay) : Nat := L.k * L.k / 2

/-- Whether the matrix ends with a singleton. -/
def single (L : KemLay) : Bool := L.k * L.k % 2 = 1

/-- The PRF outputs the idle lanes compute: three per pair after the first
`hp`, and three in the singleton, at most `prfs`. -/
def placed (L : KemLay) (hp : Nat) : Nat :=
  min (prfs L) (3 * (pairs L - hp) + if single L then 3 else 0)

/-- Buffer `N`: 168 bytes from `bt` on (`TP` here, `KG.TP` in key generation). -/
def bufOff (bt N : Nat) : Nat := bt + 168 * N

/-- Where `CBD(PRF₂(r, N))` goes: `ŷ[N]`, `e₁[N - k]`, or `e₂` at `EP`. -/
def target (L : KemLay) (N : Nat) : Nat :=
  if N < L.k then yOff L N else if N < 2 * L.k then noiseOff L (N - L.k) else EP L

/-! ## A PRF in the third state -/

/-- Word `k` of `PRF₂(r, N)`'s padded block (`Noise.seedState`) to `dst + off k`,
through `x9`: word `k` of `r` from `rb + sd`, `N` and the suffix `0x1f` by `w4`, the
final bit `0x80` of byte 135, or zero. -/
def prfWordBy (rb : Reg) (sd : Nat) (w4 : Instr) (dst : Reg) (off : Nat → Nat) (k : Nat) : List Instr :=
  if k < 4 then [.ldr .x .x9 rb (sd + 8 * k), .str .x .x9 dst (off k)]
  else if k = 4 then [w4, .str .x .x9 dst (off k)]
  else if k = 16 then [.movz .x .x9 0x8000 3, .str .x .x9 dst (off k)]
  else [.movz .x .x9 0 0, .str .x .x9 dst (off k)]

/-- `prfWordBy` with `r` at `x28 + sd` (`RB` here, `σ` at `KG.SG` in key generation) and `N`
an immediate. -/
def prfWord (sd : Nat) (dst : Reg) (off : Nat → Nat) (N k : Nat) : List Instr :=
  prfWordBy .x28 sd (.movz .x .x9 (BitVec.ofNat 16 (N + 0x1f00)) 0) dst off k

/-- The 25 words of `PRF₂(r, N)`'s padded block to `dst + off 0`, …. -/
def prfWords (sd : Nat) (dst : Reg) (off : Nat → Nat) (N : Nat) : List Instr :=
  (List.range 25).flatMap (prfWord sd dst off N)

/-- `PRF₂(r, N)`'s padded block into the third state at `ST`, `r` at `x1` and `N` and its
suffix in `x2`. -/
def prfBlock : List Instr :=
  (List.range 25).flatMap (prfWordBy .x1 0 (mov .x9 .x2) .x28 (fun k => KEM.ST + 8 * k))

/-- The call of `prfBlock`, one function for all PRF slots. -/
def prfBlockCall (sd N : Nat) : Prog isa :=
  .seq (.block (ptrTo .x1 .x28 sd ++ [.movz .x .x2 (BitVec.ofNat 16 (N + 0x1f00)) 0]))
    (Paired.linked "vg_mlkem_prf_block" (.block prfBlock))

/-- The first 128 bytes of the third state to the buffer at `x2`. -/
def prfOut : List Instr :=
  (List.range 16).flatMap fun k => [.ldr .x .x9 .x28 (KEM.ST + 8 * k), .str .x .x9 .x2 (8 * k)]

/-- The call of `prfOut` for buffer `N`, one function for all PRF slots. -/
def prfOutCall (bt N : Nat) : Prog isa :=
  .seq (.block (ptrTo .x2 .x28 (bufOff bt N))) (Paired.linked "vg_mlkem_prf_out" (.block prfOut))

/-- A main squeeze computing `PRF₂(r, N)` in the third state. -/
def slotPrf (sha3 : Bool) (sd bt N : Nat) (via : Bool := false) : Prog isa :=
  .seq (prfBlockCall sd N) (.seq (Hybrid.x3call (via := via) sha3) (.seq Paired.squeezeTailCall (prfOutCall bt N)))

/-- Main squeeze `k` of a pair whose first `m` squeezes compute `PRF₂(r, N₀)`, …. -/
def stepP (sha3 : Bool) (sd bt N₀ m k : Nat) (via : Bool := false) : Prog isa :=
  if k < m then slotPrf (via := via) sha3 sd bt (N₀ + k) else Hybrid.plainStep (via := via) sha3

/-- A pair (`Paired.pair`, its seed at `sb`, its working space at `ss` and its
entries at `off`) whose first `m` main squeezes compute `PRF₂(r, N₀)`, …. -/
def pairP (sha3 : Bool) (sb ss off sd bt : Nat) (L : KemLay) (a N₀ m : Nat) (via : Bool := false) : Prog isa :=
  seqs [Paired.initCall sb ss a (a+1) L.k,
    .seq (stepP (via := via) sha3 sd bt N₀ m 0) (.seq (stepP (via := via) sha3 sd bt N₀ m 1) (stepP (via := via) sha3 sd bt N₀ m 2)),
    Paired.rejectBoth (off+1024*a) (off+1024*(a+1)) true,
    .ite (.zero .x .x6) (Paired.extraPairCall (via := via) sha3 true) (.block []),
    .block ((Paired.saved.zipIdx.reverse.map fun (r,i) => .ldr .x r .x19 (1800+8*i)))]

/-- Share a PRF pair across the hash variants and the encapsulation and
decapsulation entry points. `pairP` already saves and restores its link
register, so this call needs no additional frame. Its name includes every
parameter that determines its code (only `k` of `L` is used by `pairP`). -/
def pairPCall (sha3 : Bool) (sb ss off sd bt : Nat) (L : KemLay) (a N₀ m : Nat) (via : Bool := false) : Prog isa :=
  .call (s!"vg_mlkem{256 * L.k}_pair_prf_{sb}_{ss}_{off}_{sd}_{bt}_{a}_{N₀}_{m}")
    (pairP (via := via) sha3 sb ss off sd bt L a N₀ m)

/-! ## PRFs in the singleton's second state -/

/-- The second state of the pair at `x19` set to `PRF₂(r, N)`'s padded block. -/
def reinitB (sd N : Nat) : List Instr := prfWords sd .x19 (fun w => 8 + 16 * w) N

/-- A main squeeze of the singleton, whose second state computes `PRF₂(r, N)`
into the buffer at `x21`. -/
def stepB (sha3 : Bool) (sd N : Nat) (via : Bool := false) : Prog isa := .seq (.block (reinitB sd N)) (Hybrid.plainStep (via := via) sha3)

/-- The singleton (`Paired.lastSample`), its second state computing
`PRF₂(r, N₀)`, `PRF₂(r, N₀ + 1)` and `PRF₂(r, N₀ + 2)` into buffers `N₀`, …. -/
def lastP (sha3 : Bool) (L : KemLay) (N₀ : Nat) (via : Bool := false) : Prog isa :=
  let a := L.k*L.k-1
  seqs [.block (Paired.init SB SS a a L.k ++ ptrTo .x21 .x28 (bufOff (TP L) N₀)),
    .seq (stepB (via := via) sha3 RB N₀) (.seq (stepB (via := via) sha3 RB (N₀ + 1)) (stepB (via := via) sha3 RB (N₀ + 2))),
    .block Rej8.rejConsts,
    Paired.reject 400 (AH+1024*a) .x22 true,
    .ite (.zero .x .x22) (Paired.fullSample (via := via) sha3 L false (L.k*L.k-1) true) (.block []),
    .block (Paired.saved.zipIdx.reverse.map fun (r,i) => .ldr .x r .x19 (1800+8*i))]

/-- Share the singleton across the hash variants and the encapsulation and
decapsulation entry points, as `pairPCall` the pairs: `lastP` saves and
restores its link register. -/
def lastPCall (sha3 : Bool) (L : KemLay) (N₀ : Nat) (via : Bool := false) : Prog isa :=
  .call (s!"vg_mlkem{256 * L.k}_last_prf_{N₀}") (lastP (via := via) sha3 L N₀)

/-- The same, for a pair that computes no PRF output. -/
def plainPairCall (sha3 : Bool) (L : KemLay) (a : Nat) (via : Bool := false) : Prog isa :=
  .call (s!"vg_mlkem{256 * L.k}_pair_{a}") (Paired.pair (via := via) sha3 L false a true)

/-! ## The matrix -/

/-- The PRF outputs pair `i` computes, after the first `hp`. -/
def pairCount (L : KemLay) (hp i : Nat) : Nat := min 3 (placed L hp - 3 * (i - hp))

/-- The matrix: the first `hp` pairs hash the message `S` (`Hybrid.pair3`),
then `between` (which computes `r`), then pairs and the singleton compute the
first `placed` PRF outputs. -/
def matrixP (sha3 : Bool) (L : KemLay) (S : Hybrid.HSrc) (between : Prog isa) (via : Bool := false) : Prog isa :=
  let hp := Hybrid.hashPairs S
  seqs (((List.range (pairs L)).filter (· < hp)).map (fun i => Hybrid.pair3 (via := via) sha3 L S (2*i) i true) ++
    [between] ++
    ((List.range (pairs L)).filter (hp ≤ ·)).map (fun i =>
      if pairCount L hp i = 0 then plainPairCall (via := via) sha3 L (2*i) else pairPCall (via := via) sha3 SB SS AH RB (TP L) L (2*i) (3*(i-hp)) (pairCount L hp i)) ++
    (if single L then
      [if placed L hp ≥ 3 * (pairs L - hp) + 3 then lastPCall (via := via) sha3 L (3 * (pairs L - hp)) else Paired.lastSample (via := via) sha3 L false true]
      else []))

/-! ## The noise and the encryption -/

/-- `SamplePolyCBD₂` of buffer `N` into its polynomial, transformed for `ŷ`. -/
def outBuf (L : KemLay) (N : Nat) : Prog isa :=
  seqs [.block (ptrTo .x0 .x28 (bufOff (TP L) N) ++ ptrTo .x1 .x28 (target L N)), Noise.cbdCall,
    if N < L.k then nttAtWithW (target L N) NS else .block []]

/-- The noise, the first `n ≥ 2k` PRF outputs in their buffers. -/
def noiseP (L : KemLay) (n : Nat) : Prog isa := seqs ((List.range (min n (prfs L))).map (outBuf L))

/-- `e₂` at `EP`, by `PRF₂` with its own permutation, if it is not one of the first `n` PRF outputs. -/
def e2P (prf : Nat → Nat → Prog isa) (L : KemLay) (n : Nat) : Prog isa :=
  if prfs L ≤ n then .block [] else prf (2 * L.k) (EP L)

/-- `v = NTT⁻¹(t̂ ∘ ŷ) + e₂ + Decompress₁(m)`, compressed and encoded, with `t̂` decoded
from the key into the first row of the matrix and `e₂` at `EP`. -/
def vRestP (L : KemLay) (ek : Reg) (eo : Nat) (m : Reg) (mo : Nat) (ct : Reg) (co : Nat) : Prog isa :=
  seqs (((List.range L.k).map fun j => dec12WAt ek (eo + 384 * j) (aOff L 0 j)) ++
    [dotAt (TP L) ((List.range L.k).map fun j => (aOff L 0 j, yOff L j)),
    nttInvAtWithW (TP L) NS, addWAt (TP L) (EP L), widenAt (TP L) (PP L),
    ddAt m mo 1 (EP L), addAt (PP L) (EP L), L.ceLAt (PP L) L.dv ct (co + 32 * L.du * L.k)])

/-- The noise, `u` and `v`, the first `n` PRF outputs in their buffers (and `e₂` at `EP` if it
is not one of them), `ek` at `x19` and the ciphertext at `x24`. -/
def encryptRestP (L : KemLay) (n : Nat) : Prog isa :=
  .seq (noiseP L n) (seqs (((List.range L.k).map (uRow L .x24 0)) ++ [vRestP L .x19 0 .x28 MB .x24 0]))

/-- Where `encryptRestBody` saves its registers: past those `kemPrologue` saves. -/
def restSave (L : KemLay) : Nat := SV L + 48

/-- The registers `encryptRestBody` saves. -/
def restOwn : List Reg := [.x30, .x24, .x19]

/-- `encryptRestP`, `ek` at `x0` and the ciphertext at `x1`, keeping `restOwn`. -/
def encryptRestBody (L : KemLay) (n : Nat) : Prog isa :=
  .seq (.block (((List.range 3).map fun k => .str .x (restOwn.getD k .x0) .x28 (restSave L + 8 * k)) ++
      ([mov .x19 .x0, mov .x24 .x1] : List Instr)))
    (.seq (encryptRestP L n)
      (.block ((List.range 3).map fun k => .ldr .x (restOwn.getD k .x0) .x28 (restSave L + 8 * k))))

/-- The encryption after the matrix: `e₂` if the matrix did not compute it (`e2P`, outside the
shared function, as it calls a Keccak backend's permutation), then one function for the
encapsulation and the decapsulation, whose name includes every parameter that determines its code. -/
def encryptRestCall (prf : Nat → Nat → Prog isa) (L : KemLay) (n : Nat) (ek : Reg) (eo : Nat) (ct : Reg)
    (co : Nat) : Prog isa :=
  .seq (e2P prf L n) (.seq (.block (ptrTo .x0 ek eo ++ ptrTo .x1 ct co))
    (.call (s!"vg_mlkem{256 * L.k}_enc_rest_{n}") (encryptRestBody L n)))

/-! ## Encapsulation and decapsulation -/

/-- `H(ek)` into `HB`, and `G(m ‖ H(ek))` into `key` and `RB` (`Hybrid.tailH`). -/
abbrev gAt (hash : FixedHashCallers.HashFn) : Prog isa := Hybrid.tailH hash

/-- The encapsulation: the pairs hashing `ek`, `G`, the pairs and singleton
computing PRF outputs, then the noise, `u`, `v` and the epilogue. -/
def encaps (sha3 : Bool) (hash : FixedHashCallers.HashFn) (prf : Nat → Nat → Prog isa) (L : KemLay) (via : Bool := false) : Prog isa :=
  .seq (Hybrid.startH L) (.seq (matrixP (via := via) sha3 L (Hybrid.ekSrc L) (gAt hash))
    (.seq (encryptRestCall prf L (placed L (Hybrid.hashPairs (Hybrid.ekSrc L))) .x25 0 .x27 0)
      (.block L.kemEpilogue)))

/-- `vg_mlkem<n>_encaps_h`: `encaps` after `hArgs`, which ignores `h` (`H(ek)` is hashed in the pairs
that sample the matrix). -/
def encapsH (sha3 : Bool) (hash : FixedHashCallers.HashFn) (prf : Nat → Nat → Prog isa) (L : KemLay) (via : Bool := false) : Prog isa :=
  .seq (.block hArgs) (encaps (via := via) sha3 hash prf L)

/-- Decapsulation after the matrix: re-encryption from the first `n` PRF
outputs in their buffers, and the selection (`Kem16.deRest`). -/
def deRestP (prf : Nat → Nat → Prog isa) (L : KemLay) (n : Nat) : Prog isa :=
  seqs [encryptRestCall prf L n .x25 (384 * L.k) .x28 (CB L), L.deCmp, .block (deSel ++ L.kemEpilogue)]

/-- The decapsulation: `m'`, `G` and `z ‖ c` to `scratch`, the pairs hashing
`z ‖ c`, `J(z ‖ c)` to `JB` (`Kem16.tailJ`), the pairs and singleton computing
PRF outputs, then the re-encryption and the selection. -/
def decaps (sha3 : Bool) (hash : FixedHashCallers.HashFn) (prf : Nat → Nat → Prog isa) (L : KemLay) (via : Bool := false) : Prog isa :=
  .seq (FixedHashDecaps.deStartUsing hash L) (.seq (.block (startJ L))
    (.seq (matrixP (via := via) sha3 L (jSrc L) (.block tailJ)) (deRestP prf L (placed L (Hybrid.hashPairs (jSrc L))))))

/-! ## Key generation -/

/-- Where `CBD(PRF₂(σ, N))` goes in key generation: `ŝ[N]` or `e[N - k]`. -/
def kgTarget (L : KemLay) (N : Nat) : Nat := if N < L.k then KG.sOff L N else noiseOff L (N - L.k)

/-- `SamplePolyCBD₂` of buffer `N` (from `KG.TP`) into its polynomial, transformed. -/
def kgOut (L : KemLay) (N : Nat) : Prog isa :=
  seqs [.block (ptrTo .x0 .x28 (bufOff (KG.TP L) N) ++ ptrTo .x1 .x28 (kgTarget L N)), Noise.cbdCall,
    nttAtWithW (kgTarget L N) KG.NS]

/-- Pair `p` of key generation's matrix (`Kem16.kgPair`, which absorbs no block of
`ek` for `p < 2`), its main squeezes computing `PRF₂(σ, 3p)`, `PRF₂(σ, 3p + 1)`
and `PRF₂(σ, 3p + 2)` instead. -/
def kgPairP (sha3 : Bool) (L : KemLay) (p : Nat) (via : Bool := false) : Prog isa :=
  pairP (via := via) sha3 KG.SB KG.SS KG.AH KG.SG (KG.TP L) L (2 * p) (3 * p) 3

/-- The noise from the six PRF outputs of the first two pairs, then paired
`PRF₂` for the rest (`e[2]` and `e[3]` of ML-KEM-1024), `ŝ` into `dk`, and the
all-zero third state (`Kem16.kgPre`). -/
def kgPre (sha3 : Bool) (L : KemLay) (via : Bool := false) : Prog isa :=
  seqs (((List.range 6).map (kgOut L)) ++
    ((List.range (L.k - 3)).map fun i => Noise.noisePairWith (via := via) sha3 nttAtWithW L true (6 + 2 * i)) ++
    ((List.range L.k).map fun j => enc12WAt (KG.sOff L j) .x27 (384 * j)) ++
    [.block (zeroState .x28 KG.ST)])

/-- The matrix after its first two pairs, each row of `t̂` as soon as its
entries are sampled (`Kem16.kgMatrixRows`). -/
def kgMatrixRows (sha3 : Bool) (L : KemLay) (via : Bool := false) : List (Prog isa) :=
  kgRows L 0 (rowsBy L 2) ++
    ((List.range (pairs L - 2)).flatMap fun q =>
      kgPair (via := via) sha3 L (q + 2) :: kgRows L (rowsBy L (q + 2)) (rowsBy L (q + 3))) ++
    (if single L then Paired.lastSample (via := via) sha3 L true true :: kgRows L (rowsBy L (pairs L)) L.k else [])

/-- The key generation: `G`, the first two pairs of the matrix computing the
first six PRF outputs, the noise, `ŝ` into `dk` and the all-zero third state
(`kgPre`), the rest of the matrix with the rows of `t̂` (`kgMatrixRows`), and
the rest of `H(ek)` (`Kem16.kgTail`). -/
def keyGen (sha3 : Bool) (hash : FixedHashCallers.HashFn) (c : Impl.Sha3.AArch64.Callee) (L : KemLay) (via : Bool := false) : Prog isa :=
  seqs [FixedHashCallers.kgAUsing hash L, kgPairP (via := via) sha3 L 0, kgPairP (via := via) sha3 L 1, kgPre (via := via) sha3 L, seqs (kgMatrixRows (via := via) sha3 L),
    kgTail c L]

end VG.Impl.MlKem.AArch64.Kem16P
