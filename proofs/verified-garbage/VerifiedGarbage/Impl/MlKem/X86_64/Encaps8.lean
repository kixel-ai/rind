module

public import VerifiedGarbage.Impl.MlKem.X86_64.DecapsJ8

/-!
# ML-KEM on x86-64: encapsulation hashing the key, with eight Keccak states

`kemEncaps8 K c b` is `kemEncaps16 K c p b` (`Encaps16.lean`) for `k = 4`, with the
functions of eight Keccak states (`Sample8.lean`) and the layout of `kemDecapsJ8`:
entries 0 to 6 of `Â` with eight states, of which the last absorbs the first three
blocks of `pad(ek)`, and the others three at a time with the fragment `b`
(`Callee4.batchH16`), which absorbs the next three blocks. So it takes three
permutations of eight states and nine of four, rather than 15 of four. (For `k = 3`,
`ek`'s nine blocks take as many permutations as the matrix's nine entries.)
-/

@[expose] public section

namespace VG.Impl.MlKem.X86_64

open VG.X86_64

namespace Encaps8

open Encaps16 (oHS hzero hblk)
open DecapsJ8 (kJ seven three)

variable (K : Kem16)

/-- `ρ` to `SB`, `Â` and `H(ek)` to `H`. -/
def mat (n : String) (b : Prog isa) (c : Bool := false) : Prog isa :=
  .seq (copy (sc oSB) (.r14, 384 * K.L.k) 32) (.seq (.block (hzero (kJ K))) (.seq (hblk (kJ K) 0) (.seq (seven K 0 c)
    (.seq (seqR (fun i => .seq (hblk (kJ K) (i + 1)) (three K n b (7 + 3 * i))) 0 3) (copy (sc oH) (sc (oHS (kJ K))) 32)))))

end Encaps8

/-- The encapsulation of the parameter set of `K`, hashing the key, with eight Keccak states, with the fragment `b`
of the implementation `c`. -/
def kemEncaps8 (K : Kem16) (c : Callee4) (b : Prog isa) : Prog isa :=
  .seq (.block Encaps.pro) (.seq (Encaps8.mat K c.hashName b c.cmp) (.seq (EncapsH.hashes c.keccak)
    (.seq (ifOk (Top16.encRest K c (.r14, 0) (.r13, 0))) (.seq (copy (.r12, 0) (sc oG) 32) (.block topEpi)))))

/-- The encapsulation of an implementation with a 16-bit sampler `p` and a
fragment `b` sampling 16-bit polynomials: with eight Keccak states for `k = 4`, if
it has their functions (`Callee4.s8`), with four otherwise. -/
def kemEncapsE (K : Kem16) (c : Callee4) (p : String × Prog isa) (b : Prog isa) : Prog isa :=
  if K.L.k = 4 ∧ c.s8 = true then kemEncaps8 K c b else kemEncaps16 K c p b

/-- The encapsulation (hashing the key) of an implementation of
`vg_mlkem_sample_ntt4`: with 16-bit polynomials if it has a 16-bit sampler
and a fragment sampling them (`Callee4.s16`, `Callee4.batchH16`), with
polynomials of `u32`s otherwise. -/
def kemEncapsSel (K : Kem16) (c : Callee4) : Prog isa :=
  match c.s16, c.batchH16 with
  | some p, some b => kemEncapsE K c p b
  | _, _ => kemEncaps K.L c

/-- `vg_mlkem768_encaps`. -/
abbrev encaps (c : Callee4) : Prog isa := kemEncapsSel kem768w c

end VG.Impl.MlKem.X86_64
