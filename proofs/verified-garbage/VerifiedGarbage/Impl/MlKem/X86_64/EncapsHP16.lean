module

public import VerifiedGarbage.Impl.MlKem.X86_64.Kem16
public import VerifiedGarbage.Impl.MlKem.X86_64.Encaps

/-!
# ML-KEM-768 on x86-64: encapsulation with `H(ek)` given, `G` and `PRF₂` in the matrix's fragments

`kemEncapsHP16 K c g p` is `kemEncapsH16` (`Kem16.lean`) with
`(K, r) = G(m ‖ H(ek))` and the outputs of `PRF₂(r, N)` computed in the fourth
Keccak state of the matrix's samplers (the functions `g` and `p`, an
implementation's `Callee4.batchG16` and `Callee4.batchP16`), rather than `G`
before the matrix, and `PRF₂` four at a time after it:

1. the prologue, `m` to `M` and `m ‖ H(ek)` to `G` (`inputs`);
2. `ρ` to `SB`, from the key;
3. the first row of `Â` with `g` (`frag0`), which computes `(K, r)`, then at
   `G`, in the first squeeze of its `k = 3` entries, and `PRF₂(r, 3)` and
   `PRF₂(r, 4)` in the two others;
4. each other row `i`, with `p` from `N₀ = pf i`, which computes
   `PRF₂(r, pf i)`, …, `PRF₂(r, pf i + 2)` in the squeezes of the three
   (`frag`): `N` from 5 in the second row, which uses two, and 0 to 2 in the
   last. Each row's outputs give polynomials of `y ‖ e₁ ‖ e₂`, with
   `SamplePolyCBD₂`. (The fragment may write a fourth polynomial after its
   three, which for the last row is polynomial 0 of `y`: so that one is
   sampled after it.)
5. if every `SampleNTT` succeeded, the rest of K-PKE.Encrypt, whose
   ciphertext goes straight to `ct`, and `K` to `key`.

So `G`, the nine entries of `Â` and the seven outputs of `PRF₂` take nine
permutations of four Keccak states, where `kemEncapsH16` takes eight, the
three of the ninth entry's sampling on its own, two of the four
instances of `PRF₂` at once, and `G`'s. With the functions of eight states
(`Callee4.s8`), the first two rows are one (`pair`): three permutations of
eight states rather than six of four. The outputs of `PRF₂` are computed
whether or not a `SampleNTT` fails.
-/

@[expose] public section

namespace VG.Impl.MlKem.X86_64

open VG.X86_64

namespace EncapsHP16

variable (K : Kem16)

/-- `m` to `M`, and `m ‖ H(ek)`, the input of `G`, to `G`. -/
def inputs : Prog isa :=
  .seq (copy (sc (oG + 32)) (.rsi, 0) 32) (.seq (copy (sc oM) (.rbp, 0) 32) (copy (sc oG) (.rbp, 0) 32))

/-- The first polynomial sampled from the fragment of row `i` (for `k = 3`): 3 in the first row,
5 in the second, and 0 in the last. -/
def pf (i : Nat) : Nat := if i = 0 then 3 else if i = 1 then 5 else 0

/-- How many polynomials are sampled from the fragment of row `i`: two in the first two rows, three in the last. -/
def pn (i : Nat) : Nat := if i = 2 then 3 else 2

/-- The output of the fragment of row `i` the first of them is sampled from: the first row's computes
`(K, r)` before it. -/
def p0 (i : Nat) : Nat := if i = 0 then 1 else 0

/-- `SamplePolyCBD₂(PRF₂(r, pf i + j))` to polynomial `pf i + j`, from output
`p0 i + j` of the fragment of row `i`. -/
def cbdP (A : Arith) (i j : Nat) : Prog isa :=
  cbd2_16At A (sc (K.oW + Sample4.oPO + 128 * (p0 i + j))) (Top16.rP K (pf i + j))

/-- Row 0 of `Â`: `G`'s input to the samplers' working space, the seeds of entries 0 to 3, and
`g`, which samples the first three and computes `(K, r)`, then to `G`, and two outputs of `PRF₂`, and
the polynomials sampled from them. -/
def frag0 (A : Arith) (n : String) (g : Prog isa) : Prog isa :=
  .seq (copy (sc (K.oW + Sample4.oPS)) (sc oG) 64)
    (.seq (seedAt 0 0 0) (.seq (seedAt 1 0 1) (.seq (seedAt 2 0 2) (.seq (seedAt 3 1 0)
      (.seq (Encaps.samplePAt n g 2 (Top16.aP K 0) (sc K.oW))
        (.seq (copy (sc oG) (sc (K.oW + Sample4.oPO)) 64) (seqR (cbdP K A 0) 0 2)))))))

/-- Row `i` of `Â`, `0 < i`: `r` to the samplers' working space (which the fragment
before may have overwritten), the seeds of entries `3i` to `3i + 3`, and
`p`, which samples the first three and computes outputs of `PRF₂`, and the
polynomials sampled from `pn i` of them. -/
def frag (A : Arith) (n : String) (p : Prog isa) (i : Nat) : Prog isa :=
  .seq (copy (sc (K.oW + Sample4.oPS)) (sc (oG + 32)) 32)
    (.seq (seedAt 0 i 0) (.seq (seedAt 1 i 1) (.seq (seedAt 2 i 2) (.seq (seedAt 3 (i + 1) 0)
      (.seq (Encaps.samplePAt n p (pf i) (Top16.aP K (3 * i)) (sc K.oW))
        (seqR (cbdP K A i) 0 (pn i)))))))

/-- `SamplePolyCBD₂(PRF₂(r, 3 + j))` to polynomial `3 + j`, from the output of
the eight-way squeezes, which the fourth state of the first group (`j < 2`)
or of the second has in its buffer. -/
def cbd8 (A : Arith) (j : Nat) : Prog isa :=
  cbd2_16At A (sc (K.oW + 8192 * (j / 2) + (Sample4.oBuf + 504 * 3 + 168 * (1 + j % 2)))) (Top16.rP K (3 + j))

/-- Rows 0 and 1 of `Â` with eight Keccak states: the seeds (of which entry 3's
is also the fourth of the first group), the squeezes of their six entries, of `G` and of
`PRF₂(r, 3)`, …, `PRF₂(r, 6)`, `(K, r)` to `G` and the polynomials sampled from the outputs of `PRF₂`,
before the working space they are in is used again, and the entries. -/
def pair (A : Arith) (c : Bool := false) : Prog isa :=
  .seq (seqR (fun k => seedAt k (k / 3) (k % 3)) 0 8)
    (.seq (start16 0 K.oA K.oW) (.seq (start16 102 (K.oA + 1536) (K.oW + 8192)) (.seq (squeezeG16 K.oW oG)
      (.seq (copy (sc oG) (sc (K.oW + (Sample4.oBuf + 504 * 3))) 64)
        (.seq (seqR (cbd8 K A) 0 4) (.seq (fin3At 0 K.oA K.oW c) (fin3At 102 (K.oA + 1536) (K.oW + 8192) c)))))))

/-- The rows of `Â` and the noise: the first two at once if the implementation has
the functions of eight states. -/
def rows (c : Callee4) (g p : Prog isa) : Prog isa :=
  if c.s8 = true then .seq (pair K c.arith c.cmp) (frag K c.arith c.prfName p 2)
  else .seq (frag0 K c.arith c.gName g) (.seq (frag K c.arith c.prfName p 1) (frag K c.arith c.prfName p 2))

/-- `(K, r) = G` of the 64 bytes at `G` to `G`, and K-PKE.Encrypt of the key at `E` and the message
at `M`, with the randomness `r`, to `Cp`: `ρ` to `SB`, the rows of `Â` with `G` and the
noise, and the rest if every `SampleNTT` succeeded. -/
def encrypt (c : Callee4) (g p : Prog isa) (E Cp : Ptr) : Prog isa :=
  .seq (copy (sc oSB) (E.1, E.2 + 384 * K.L.k) 32)
    (.seq (rows K c g p) (ifOk (K.L.kpkeEncAt c.mul Cp (sc K.oA) E (sc K.oR) (sc oM) (sc K.oZ))))

end EncapsHP16

open EncapsH in
/-- ML-KEM-768's encapsulation with `H(ek)` given, with 16-bit polynomials,
computing `G` and the outputs of `PRF₂` with the matrix's samplers `g` and `p` of the
implementation `c`: the ciphertext straight to `ct`. -/
def kemEncapsHP16 (K : Kem16) (c : Callee4) (g p : Prog isa) : Prog isa :=
  .seq (.block pro) (.seq EncapsHP16.inputs (.seq (EncapsHP16.encrypt K c g p (.r14, 0) (.r13, 0))
    (.seq (copy (.r12, 0) (sc oG) 32) (.block topEpi))))

/-- ML-KEM-768's encapsulation with `H(ek)` given of an implementation of
`vg_mlkem_sample_ntt4`: computing `G` and `PRF₂` in the matrix's fragments if it has
a 16-bit sampler and the fragments (`Callee4.s16`, `Callee4.batchG16`, `Callee4.batchP16`), as
`kemEncapsHSel` otherwise. -/
def kemEncapsHPSel (c : Callee4) : Prog isa :=
  match c.s16, c.batchG16, c.batchP16 with
  | some _, some g, some p => kemEncapsHP16 kem768w c g p
  | _, _, _ => kemEncapsHSel kem768w c

/-- `vg_mlkem768_encaps_h`. -/
abbrev encapsH (c : Callee4) : Prog isa := kemEncapsHPSel c

end VG.Impl.MlKem.X86_64
