module

public import VerifiedGarbage.Impl.MlKem.X86_64.DecapsJ16

/-!
# ML-KEM on x86-64: decapsulation with eight Keccak states

`kemDecapsJ8 K c b` is `kemDecapsJ16 K c p b` (`DecapsJ16.lean`) with the functions of
eight Keccak states (`Sample8.lean`), and `G`, `PRF₂` and `J` in the states that
the matrix's entries leave:

1. `first`: entries 0 to 5 of `Â` with eight states, of which the fourth computes
   `(K', r') = G(m' ‖ h)` (in the first of the three permutations) and the last
   absorbs the first three blocks of `pad(z ‖ c)`;
2. `second`, for `k = 4`: entries 6 to 12 with eight states, the last absorbing
   the next three blocks;
3. `row`: the last three entries with the fragment `b` (`Callee4.batchH16`), as there,
   and the next three blocks;
4. `noise`: the outputs of `PRF₂` in three of four states, the other absorbing
   the last three blocks (`Sample4.prfJ`), and the polynomials sampled from them.

So `k = 3` takes three permutations of eight states and six of four, rather than 11 of
four and one of one, and `k = 4` takes six of each. The sponge's state stays in one place: where `b`, `prfJ` and
`squeezeJ8` have it in a working space (`kJ`) that starts 9664 bytes after the first.
-/

@[expose] public section

namespace VG.Impl.MlKem.X86_64

open VG.X86_64

/-- `Sample8.squeezeJ8` of the working spaces `sc oz` and `sc (oz + 8192)`, with the sponge at `sc os`. -/
def squeezeJ16 (oz os : Nat) : Prog isa :=
  .seq (.block (lea .rdi (sc oz) ++ lea .rsi (sc (oz + 8192)) ++ lea .rdx (sc os)))
    (.call "vg_mlkem16_sample8_squeeze_j_avx512" Sample8.squeezeJ8)

/-- `Sample4.prfJ` with the working space `sc oz` and, as a sampler's polynomials, `sc oa`. -/
def prfJAt (oa oz : Nat) : Prog isa :=
  .seq (.block (lea .rdi (sc 0) ++ lea .rsi (sc oa) ++ lea .rdx (sc oz))) (.call "vg_mlkem16_prf_j_avx512" (Sample4.prfJ true (Sample4.squeezeCall true)))

namespace DecapsJ8

open Encaps16 (oHS oHB hzero)
open DecapsJ16 (jblk)

variable (K : Kem16)

/-- The layout with the working space of `b` and `prfJ`, whose sponge is past the two of the
functions of eight states. -/
def kJ : Kem16 := { K with oW := K.oW + 9664 }

/-- `m' ‖ h`, the input of `G`, to `G`, and its padded block to the fourth state of the first working space. -/
def gload : Prog isa :=
  .seq (copy (sc oG) (sc oM) 32) (.seq (copy (sc (oG + 32)) (.rbp, 768 * K.L.k + 32) 32)
    (.block (lea .rdi (sc K.oW) ++ lea .r11 (sc oG) ++ Sample8.gload .rdi)))

/-- The seeds of entries `e` to `e + 7`. -/
def seeds (e : Nat) : Prog isa := seqR (fun i => seedAt i ((e + i) / K.L.k) ((e + i) % K.L.k)) 0 8

/-- Entries 0 to 5 of `Â`, `(K', r')` to `G`, and the first three blocks of `pad(z ‖ c)`. -/
def first (c : Bool := false) : Prog isa :=
  .seq (jblk (kJ K) 0) (.seq (seeds K 0) (.seq (start16 0 K.oA K.oW) (.seq (start16 102 (K.oA + 1536) (K.oW + 8192))
    (.seq (gload K) (.seq (squeezeJ16 K.oW (oHS (kJ K)))
      (.seq (copy (sc oG) (sc (K.oW + (Sample4.oBuf + 504 * 3))) 64)
        (.seq (fin3At 0 K.oA K.oW c) (fin3At 102 (K.oA + 1536) (K.oW + 8192) c))))))))

/-- Entries `e` to `e + 6` of `Â`, and the sponge's next three blocks. -/
def seven (e : Nat) (c : Bool := false) : Prog isa :=
  .seq (seeds K e) (.seq (start16 0 (K.oA + 512 * e) K.oW) (.seq (start16 136 (K.oA + 512 * (e + 4)) (K.oW + 8192))
    (.seq (squeezeJ16 K.oW (oHS (kJ K)))
      (.seq (fin16 0 (K.oA + 512 * e) K.oW c) (fin3At 136 (K.oA + 512 * (e + 4)) (K.oW + 8192) c)))))

/-- Entries `e` to `e + 2` of `Â`, and the sponge's next three blocks. (The fourth seed, whose state absorbs them, stays
another entry's.) -/
def three (n : String) (b : Prog isa) (e : Nat) : Prog isa :=
  .seq (seqR (fun i => seedAt i ((e + i) / K.L.k) ((e + i) % K.L.k)) 0 3) (Encaps.sampleHAt n b (Top16.aP K e) (sc (kJ K).oW))

/-- Entries 6 to 12 of `Â`, and the next three blocks. -/
def second (c : Bool := false) : Prog isa := .seq (jblk (kJ K) 1) (seven K 6 c)

/-- The last three entries, and the next three blocks. -/
def row (n : String) (b : Prog isa) : Prog isa := .seq (jblk (kJ K) (K.L.k - 2)) (three K n b (K.L.k * K.L.k - 3))

/-- `SamplePolyCBD₂(PRF₂(r', N))` to polynomial `N`. -/
def cbdJ (A : Arith) (N : Nat) : Prog isa :=
  cbd2_16At A (sc ((kJ K).oW + (Sample4.oBuf + 504 * (N % 3) + 168 * (N / 3)))) (Top16.rP K N)

/-- The outputs of `PRF₂`, the last three blocks, `K̄` to `KB` and the polynomials sampled from the outputs. -/
def noise (A : Arith) : Prog isa :=
  .seq (jblk (kJ K) (K.L.k - 1)) (.seq (copy (sc ((kJ K).oW + Sample4.oPJ)) (sc (oG + 32)) 32) (.seq (prfJAt K.oR (kJ K).oW)
    (.seq (copy (sc oKB) (sc (oHS (kJ K))) 32) (seqR (cbdJ K A) 0 (2 * K.L.k + 1)))))

/-- `ρ` to `SB`, `Â`, `(K', r')` to `G`, `J(z ‖ c)` to `KB`, and the noise. -/
def mat (c : Callee4) (b : Prog isa) : Prog isa :=
  .seq (copy (sc oSB) (.rbp, 384 * K.L.k + 384 * K.L.k) 32) (.seq (.block (hzero (kJ K))) (.seq (first K c.cmp)
    (.seq (if K.L.k = 4 then second K c.cmp else .block []) (.seq (row K c.hashName b) (noise K c.arith)))))

end DecapsJ8

open Decaps in
/-- The decapsulation of the parameter set of `K`, with eight Keccak states, with the fragment `b` of the
implementation `c`. -/
def kemDecapsJ8 (K : Kem16) (c : Callee4) (b : Prog isa) : Prog isa :=
  .seq (.block pro) (.seq (K.L.kpkeDecAt c.mul (sc oM) (.rbp, 0) (.r14, 0) (sc K.oZ)) (.seq (DecapsJ8.mat K c b)
    (.seq (ifOk (K.L.kpkeEncAt c.mul (sc oCT16) (sc K.oA) (.rbp, 384 * K.L.k) (sc K.oR) (sc oM) (sc K.oZ)))
      (.seq (selectAt oCT16 K.L.ctLen) (.block topEpi)))))

/-- The decapsulation of an implementation with a 16-bit sampler `p` and a
fragment `b` sampling 16-bit polynomials: with eight Keccak states, if it has
their functions (`Callee4.s8`), with four otherwise. -/
def kemDecapsJ (K : Kem16) (c : Callee4) (p : String × Prog isa) (b : Prog isa) : Prog isa :=
  if c.s8 = true then kemDecapsJ8 K c b else kemDecapsJ16 K c p b

/-- The decapsulation of an implementation of `vg_mlkem_sample_ntt4`: with
16-bit polynomials, hashing `z ‖ c` in the matrix's fragments, if it has a
16-bit sampler and a fragment sampling them (`Callee4.s16`,
`Callee4.batchH16`), with polynomials of `u32`s otherwise. -/
def kemDecapsSel (K : Kem16) (c : Callee4) : Prog isa :=
  match c.s16, c.batchH16 with
  | some p, some b => kemDecapsJ K c p b
  | _, _ => kemDecaps K.L c

/-- `vg_mlkem768_decaps`. -/
abbrev decaps (c : Callee4) : Prog isa := kemDecapsSel kem768w c

end VG.Impl.MlKem.X86_64
