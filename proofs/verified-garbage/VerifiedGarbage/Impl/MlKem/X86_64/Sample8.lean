module

public import VerifiedGarbage.Impl.MlKem.X86_64.SampleH
public import VerifiedGarbage.Impl.Sha3.X86_64.X4Reg

/-!
# ML-KEM on x86-64: `SampleNTT` on eight seeds at once, with AVX-512

Permuting eight states of Keccak in `zmm` registers (`X4R.permute8R`) takes
less time than permuting four in `ymm` registers twice. So eight seeds are
sampled as two groups of four, each with the layout of
`vg_mlkem16_sample_ntt4_avx512` (`Sample4.lean`) in a working space of its
own, by three functions:

* `start(seeds = rdi, a = rsi, scratch = rdx)` writes the round constants
  and the padded seeds of a group, as that function does first;
* `squeeze8(p = rdi, q = rsi)` permutes the states of the groups with the
  working spaces `p` and `q` together, and squeezes a block of each, three
  times;
* `fin(seeds = rdi, a = rsi, scratch = rdx) -> eax` is the rest of that
  function, from the three blocks: it returns the polynomials of a group.

Where only six seeds are needed, the two fourth states compute `(K, r) = G(m)`
in the first permutation, and `PRF₂(r, 3)` to `PRF₂(r, 6)` in the others:

* `squeezeG8(p = rdi, q = rsi, m = rdx)` is `squeeze8` with those, which it
  leaves in the buffers of the fourth states;
* `fin3(seeds = rdi, a = rsi, scratch = rdx) -> eax` is `fin` for the first
  three seeds of a group.

Every address and branch of the first two depends only on the pointers.
-/

@[expose] public section

namespace VG.Impl.MlKem.X86_64.Sample8

open VG.X86_64
open VG.Impl.MlKem.X86_64.Sample4
open VG.Impl.Sha3.X86_64.X4 (rcTable)

/-- The round constants and the padded seeds of four states. -/
def start : Prog isa := .block (pro ++ rcTable .rbx (oRc / 32) ++ absorb4 ++ epi)

/-- The first 168 bytes of each of the four states at `p`, to `d + 504 k` for state `k`. -/
def ext (p d : Reg) : List Instr :=
  (List.range 4).flatMap fun k => (List.range 21).flatMap fun i =>
    [.mov .rax (.mem (at_ p (32 * i + 8 * k))), .store (at_ d (504 * k + 8 * i)) .rax]

/-- Permute the eight states of `rdi` and `rsi`, and squeeze a block of each to `r8` and `r9`. -/
def step8 : Prog isa :=
  .seq (.block [.mov .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 oRc))])
    (.seq Impl.Sha3.X86_64.X4R.permute8R (.block (ext .rdi .r8 ++ ext .rsi .r9 ++
      ([.alu .add .r8 (.imm 168), .alu .add .r9 (.imm 168)] : List Instr))))

/-- `step8` as a call of a function, which `squeeze8` and `squeezeG8` share. -/
def stepCall : Prog isa := .call "vg_mlkem16_sample8_step_avx512" step8

/-- The registers of `step8`, and the count of three squeezes in `r10`. -/
def init8 : List Instr :=
  [.mov .rcx (.reg .rdi), .alu .add .rcx (.imm (BitVec.ofNat 32 oBuf)), .mov .r8 (.reg .rcx),
    .mov .r9 (.reg .rsi), .alu .add .r9 (.imm (BitVec.ofNat 32 oBuf)), .mov32 .r10 (.imm 3)]

/-- Three blocks of each of the eight states. -/
def squeeze8 (st : Prog isa := stepCall) : Prog isa :=
  .seq (.block init8) (.loop (.seq st (.block [.alu .sub .r10 (.imm 1)])) .ne)

/-- The polynomials of four seeds, from three blocks of each. -/
def fin (c : Bool := false) : Prog isa := .seq (.block pro) (finCall c)

/-! ## Three seeds in each group, `G`, and outputs of `PRF₂`

`squeezeG8(p = rdi, q = rsi, m = rdx)` is `squeeze8` for groups of three
seeds: in the first squeeze the fourth state of the first group computes
`(K, r) = G(m)`, of the 64 bytes at `m`, and in the two others the fourth state
of each group computes `PRF₂(r, N)`, as `Sample4.sampleG`'s does, for `N` 3 and
4 in the first group and 5 and 6 in the second. The block of the fourth state,
which no seed reads, starts with the output. `fin3` is `fin` for such a group. -/

/-- Lane `j` of the padded block of `G`'s input, at `r11`, to the fourth state of `p`. -/
def gplane (p : Reg) (j : Nat) : List Instr :=
  (if j < 8 then [.mov .rax (.mem (at_ .r11 (8 * j)))]
    else if j = 8 then [.movImm64 .rax 0x8000000000000006#64]
    else [.alu32 .xor .rax (.reg .rax)]) ++ ([.store (at_ p (32 * j + 24)) .rax] : List Instr)

/-- The fourth state of `p`: the padded block of `G`'s input. -/
def gload (p : Reg) : List Instr := (List.range 25).flatMap (gplane p)

/-- Lane `j` of the padded block of `σ ‖ N` to the fourth state of `p`, with `σ` at `r11`, and
lane 4 (`N` and SHAKE's suffix) `v` less `r10`. -/
def plane (p : Reg) (v j : Nat) : List Instr :=
  (if j < 4 then [.mov .rax (.mem (at_ .r11 (8 * j)))]
    else if j = 4 then [.mov32 .rax (.imm (BitVec.ofNat 32 v)), .alu .sub .rax (.reg .r10)]
    else if j = 16 then [.movImm64 .rax 0x8000000000000000#64]
    else [.alu32 .xor .rax (.reg .rax)]) ++ ([.store (at_ p (32 * j + 24)) .rax] : List Instr)

/-- The fourth state of `p`: the padded block of `σ ‖ N`. -/
def pload (p : Reg) (v : Nat) : List Instr := (List.range 25).flatMap (plane p v)

/-- `r11` to `r`, the second half of `G`'s output in the buffer of the first fourth state, and
one squeeze less. -/
def gnext : List Instr :=
  [.mov .r11 (.reg .rdi), .alu .add .r11 (.imm (BitVec.ofNat 32 (oBuf + 504 * 3 + 32))), .alu .sub .r10 (.imm 1)]

/-- Three blocks of each of the eight states, the fourth of the first group computing `G` and then
that of each group `PRF₂(r, N)`. -/
def squeezeG8 (st : Prog isa := stepCall) : Prog isa :=
  .seq (.block (.mov .r11 (.reg .rdx) :: init8)) (.seq (.block (gload .rdi)) (.seq st (.seq (.block gnext)
    (.loop (.seq (.block (pload .rdi 0x1f05 ++ pload .rsi 0x1f07))
      (.seq st (.block [.alu .sub .r10 (.imm 1)]))) .ne))))

/-! ## Three blocks of a sponge

`squeezeJ8(p = rdi, q = rsi, m = rdx)` is `squeeze8` with the fourth state of
the second group absorbing three blocks of `J`'s input (SHAKE256, rate 136): the
state of that sponge is at `m` (200 bytes) and the blocks after it (408 bytes),
as at `Sample4.oHS` in a working space. The fourth state of the first group is
squeezed as it is. -/

/-- The sponge's state to the fourth state of `rsi`. -/
def jload : List Instr :=
  (List.range 25).flatMap fun i => [.mov .rax (.mem (at_ .r11 (8 * i))), .store (at_ .rsi (32 * i + 24)) .rax]

/-- The block at `r11 + 200` XORed into the fourth state of `rsi`, and `r11` to the next. -/
def jxor : List Instr :=
  ((List.range 17).flatMap fun i => [.mov .rax (.mem (at_ .r11 (200 + 8 * i))),
    .alu .xor .rax (.mem (at_ .rsi (32 * i + 24))), .store (at_ .rsi (32 * i + 24)) .rax]) ++
  [.alu .add .r11 (.imm 136)]

/-- The fourth state of `rsi` back to the sponge's. -/
def jsave : List Instr := .alu .sub .r11 (.imm 408) ::
  (List.range 25).flatMap fun i => [.mov .rax (.mem (at_ .rsi (32 * i + 24))), .store (at_ .r11 (8 * i)) .rax]

/-- Three blocks of each of the eight states, the last of them absorbing three. -/
def squeezeJ8 (st : Prog isa := stepCall) : Prog isa :=
  .seq (.block (.mov .r11 (.reg .rdx) :: init8)) (.seq (.block jload)
    (.seq (.loop (.seq (.block jxor) (.seq st (.block [.alu .sub .r10 (.imm 1)]))) .ne) (.block jsave)))

/-- The polynomials of three seeds, from three blocks of each. -/
def fin3 (c : Bool := false) : Prog isa := .seq (.block pro) (tailCall true c)

end VG.Impl.MlKem.X86_64.Sample8
