module

public import VerifiedGarbage.Impl.MlKem.X86_64.EncapsH

/-!
# ML-KEM on x86-64: encapsulation hashing the key (`vg_mlkem768_encaps`, `vg_mlkem1024_encaps`)

`kemEncaps L c (ek = rdi, m = rsi, key = rdx, ct = rcx, scratch = r8) -> eax`:
`ML-KEM.Encaps_internal(ek, m)` (FIPS 203 Algorithm 17) of the parameter
set `L`, computing `H(ek)` itself (`VG.Spec.MlKem.encapsContract`). It keeps
the pointers in the registers `kemEncapsH` (`EncapsH.lean`) keeps them in
(`scratch` in `rbx`, `m` in `rbp`, `key` in `r12`, `ct` in `r13` and `ek`
in `r14`), and is `kemEncapsH` but for `H(ek)`, which it computes with the
sponge functions to `H` first (`hashEk`). With 16-bit polynomials, the
matrix's sampling absorbs `pad(ek)` instead (`kemEncaps16`, `Encaps16.lean`),
with `nb` fragments, each sampling three entries with `sampleHAt`.
-/

@[expose] public section

namespace VG.Impl.MlKem.X86_64

open VG.X86_64

namespace Encaps

/-- Save the callee-saved registers, keep the pointers, and `r15 ← 1`. -/
def pro : List Instr := topPro .r8 [(.rbp, .rsi), (.r12, .rdx), (.r13, .rcx), (.r14, .rdi)]

variable (L : Kem)

/-- `H(ek)` to `H`, with the sponge functions of the permutation `K`. -/
def hashEk (K : VG.Impl.Sha3.X86_64.Stream.Callee) : Prog isa := hashAtWith K [((.r14, 0), L.ekLen)] 136 6 (sc oH) 32

/-- The number of fragments: `|pad(ek)| / 408`. -/
def nb : Nat := (L.ekLen / 136 + 1) / 3

/-- A call of the sampler `b` (named `n`) on the four seeds at `scratch` and the polynomials
from `a`, with the working space `scr`, and `r15 ← r15 ∧ result`. -/
def sampleHAt (n : String) (b : Prog isa) (a scr : Ptr) : Prog isa :=
  .seq (.block (lea .rdi (sc 0) ++ lea .rsi a ++ lea .rdx scr)) (.seq (.call n b) (.block [.alu32 .and .r15 (.reg .rax)]))

/-- A call of `p` (`Sample4.sampleP` or `Sample4.sampleG`, named `n`) on the four seeds at `scratch` and
the polynomials from `a`, with the working space `scr`, for the outputs of `PRF₂` from
`N₀`, and `r15 ← r15 ∧ result`. -/
def samplePAt (n : String) (p : Prog isa) (N₀ : Nat) (a scr : Ptr) : Prog isa :=
  .seq (.block ((lea .rdi (sc 0) ++ lea .rsi a ++ lea .rdx scr) ++
    ([.mov32 .r9 (.imm (BitVec.ofNat 32 (0x1f00 + N₀)))] : List Instr)))
    (.seq (.call n p) (.block [.alu32 .and .r15 (.reg .rax)]))

end Encaps

open Encaps in
/-- The encapsulation of the parameter set `L`. -/
def kemEncaps (L : Kem) (c : Callee4) : Prog isa :=
  .seq (.block pro) (.seq (hashEk L c.keccak) (.seq (EncapsH.hashes c.keccak) (.seq (encrypt L c (.r14, 0))
    (.seq (EncapsH.out L) (.block topEpi)))))

end VG.Impl.MlKem.X86_64
