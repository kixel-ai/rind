module

public import VerifiedGarbage.Impl.MlKem.X86_64.Sample4

/-!
# ML-KEM on x86-64: three entries of the matrix and three blocks of `H(ek)` at once

`sampleH` is a function that encapsulation calls, with
the interface of `vg_mlkem_sample_ntt4_avx2` (`Sample4.lean`): `seeds` in
`rdi`, `a` in `rsi` and `scratch` in `rdx`. It runs `SampleNTT` on the first
three seeds to the first three polynomials from `a`, as
`vg_mlkem_sample_ntt4_avx2` does, while the fourth state of the four
Keccak states, which that function uses for a fourth seed, absorbs three
blocks of the input of `H = SHA3-256` (rate 136): the state of that sponge
is at `scratch + 6720` (`oHS`, 200 bytes, as `[u64; 25]`), and the three
blocks at `scratch + 6920` (`oHB`, 408 bytes), past what the sampling uses.

The code is `vg_mlkem_sample_ntt4_avx2`'s with three changes:

1. After the padded seeds are written to the four states, the fourth state
   is overwritten with the sponge's state (`hload`).
2. Each of the three squeezes first XORs the next block (17 lanes, from
   `r8`, which the permutation keeps) into the fourth state (`hxor`), so
   that its permutation is the sponge's absorption of that block.
3. After the three squeezes, the fourth state is stored back as the
   sponge's (`hsave`), and only the first three seeds are sampled
   (`run1 0` to `run1 2`, then `tail3`): if one of them has fewer than 256
   coefficients, the two more squeezes permute all four states again (the
   fourth is no longer needed), and each of the three runs 112 more
   iterations.

The fourth state's output is copied to the fourth buffer, which nothing
reads. The XOR and the copies have fixed addresses, so the sponge's state
and blocks do not affect timing; the sampling's branches and addresses
depend on the first three seeds only.
-/

@[expose] public section

namespace VG.Impl.MlKem.X86_64.Sample4

open VG.X86_64
open VG.Impl.Sha3.X86_64.X4 (rcTable)

/-- The state of the sponge of `H` (200 bytes) and its next three blocks
(408 bytes), in the scratch space. -/
def oHS : Nat := 6720
def oHB : Nat := 6920

/-- The sponge's state to the fourth state (lane `i` at byte `32 i + 24`). -/
def hload : List Instr :=
  (List.range 25).flatMap fun i => [.mov .rax (.mem (at_ .rbx (oHS + 8 * i))), .store (at_ .rbx (32 * i + 24)) .rax]

/-- The block at `r8` XORed into the fourth state, and `r8` to the next. -/
def hxor : List Instr :=
  ((List.range 17).flatMap fun i => [.mov .rax (.mem (at_ .r8 (8 * i))),
    .alu .xor .rax (.mem (at_ .rbx (32 * i + 24))), .store (at_ .rbx (32 * i + 24)) .rax]) ++
  [.alu .add .r8 (.imm 136)]

/-- A block XORed into the fourth state, then a squeeze. -/
def squeezeH (fast : Bool := false) (sq : Prog isa := squeeze fast) : Prog isa := .seq (.block hxor) sq

/-- The three squeezes, each absorbing a block from `scratch + oHB`. -/
def squeezesH (fast : Bool := false) (sq : Prog isa := squeeze fast) : Prog isa :=
  .seq (.block [.mov .r8 (.reg .rbx), .alu .add .r8 (.imm (BitVec.ofNat 32 oHB))])
    (blocks oBuf 168 3 (squeezeH fast sq))

/-- The fourth state back to the sponge's. -/
def hsave : List Instr :=
  (List.range 25).flatMap fun i => [.mov .rax (.mem (at_ .rbx (32 * i + 24))), .store (at_ .rbx (oHS + 8 * i)) .rax]

/-- `r14` is 1 if each of the first three seeds has 256 coefficients, and 0 otherwise. -/
def cntFlags3 : List Instr := .mov32 .r14 (.imm 1) :: (List.range 3).flatMap fun k =>
  [.mov .rax (.mem (at_ .rbx (oCnt + 8 * k))), .shift .shr .rax 8, .alu32 .and .r14 (.reg .rax)]

/-- Two more blocks of each state, and 112 more iterations on each of the first three seeds. -/
def more3 (fast : Bool := false) (w16 : Bool := false) (sq : Prog isa := squeeze fast) (c : Bool := false) : Prog isa :=
  .seq (.block [.mov32 .r14 (.imm 1)]) (.seq (squeezes 0 2 fast sq) (.seq (.block tabAddr)
    (.seq (run2 0 w16 fast c) (.seq (run2 1 w16 fast c) (.seq (run2 2 w16 fast c) (.block cntFlags3))))))

/-- If one of the first three seeds has fewer than 256 coefficients, `more3`; then the return value. -/
def tail3 (fast : Bool := false) (w16 : Bool := false) (sq : Prog isa := squeeze fast) (c : Bool := false) : Prog isa :=
  .seq (.block (cntFlags3 ++ ([.alu32 .cmp .r14 (.imm 0)] : List Instr)))
    (.seq (.ite .e (more3 fast w16 sq c) (.block [])) (.block (([.vop .vzeroupper] : List Instr) ++ epi)))

/-- What the samplers of three seeds end with: the sampling, and the return. -/
def sampleTail (fast : Bool := false) (w16 : Bool := false) (sq : Prog isa := squeeze fast) (c : Bool := false) : Prog isa :=
  .seq (.block tabAddr) (.seq (run1 0 w16 fast c) (.seq (run1 1 w16 fast c) (.seq (run1 2 w16 fast c) (tail3 fast w16 sq c))))

/-- `sampleTail`, with 16-bit coefficients, as a call of a function, which the samplers of
three seeds share. -/
def tailCall (fast : Bool) (c : Bool := false) : Prog isa :=
  .call (bif c then "vg_mlkem16_sample_tail_vbmi2" else bif fast then "vg_mlkem16_sample_tail_avx512" else "vg_mlkem16_sample_tail_avx2")
    (sampleTail fast true (squeezeCall fast) c)

/-- Three entries of the matrix and three blocks of `H`'s sponge, with
32-bit coefficients or, if `w16`, 16-bit ones. -/
def sampleH (fast : Bool := false) (w16 : Bool := false) (sq : Prog isa := squeeze fast)
    (tl : Prog isa := sampleTail fast w16 sq) : Prog isa :=
  .seq (.block (pro ++ rcTable .rbx (oRc / 32) ++ absorb4)) (.seq (.block hload) (.seq (squeezesH fast sq)
    (.seq (.block hsave) tl)))

/-- The three squeezes, the first `m ≤ 3` each absorbing a block from
`scratch + oHB`, with the fourth state saved as the sponge's after the
`m`-th (before the first, for `m = 0`). -/
def squeezesHM (fast : Bool) (m : Nat) (sq : Prog isa := squeeze fast) : Prog isa :=
  .seq (if m = 0 then .block [] else squeezesH' fast m sq)
    (.seq (.block hsave) (if m = 3 then .block [] else squeezes m (3 - m) fast sq))
where
  /-- The first `m` squeezes, each absorbing a block. -/
  squeezesH' (fast : Bool) (m : Nat) (sq : Prog isa := squeeze fast) : Prog isa :=
    .seq (.block [.mov .r8 (.reg .rbx), .alu .add .r8 (.imm (BitVec.ofNat 32 oHB))])
      (blocks oBuf 168 m (squeezeH fast sq))

/-- `sampleH` absorbing only the first `m ≤ 3` of the three blocks: three
entries of the matrix, with 16-bit coefficients, and `m` blocks of `H`'s
sponge. -/
def sampleHM (fast : Bool) (m : Nat) (sq : Prog isa := squeeze fast)
    (tl : Prog isa := sampleTail fast true sq) : Prog isa :=
  .seq (.block (pro ++ rcTable .rbx (oRc / 32) ++ absorb4)) (.seq (.block hload) (.seq (squeezesHM fast m sq) tl))

/-! ## Outputs of `PRF₂` in the fourth state

`sampleP` runs `SampleNTT` on the first three seeds as `sampleHM fast 0`
does, while the fourth state computes `PRF₂(σ, N₀)` to `PRF₂(σ, N₀ + 2)`
(SHAKE256 of `σ ‖ N`, 128 bytes): before each of the three squeezes it
is overwritten with the padded block of `σ ‖ N` (`σ` at `scratch + oPS`,
`r9` holding lane 4: `N` and SHAKE's suffix), and after it the first 128
bytes of its output go to `scratch + oPO + 128 i` (`r8`, which the
permutation keeps, as it keeps `r9`). The input of `PRF₂` is one block of
SHAKE256 (rate 136) and its output fewer bytes than the rate, so each is
one permutation. The stores have fixed addresses, so `σ` does not affect
timing. It is a function (`Callee4.prfName`), called with `0x1f00 + N₀` in
`r9`, which key generation and encapsulation share. -/

/-- `σ` (32 bytes) and the three outputs of `PRF₂` (384 bytes), in the
scratch space, past what the sampling and the sponge of `H` use. -/
def oPS : Nat := 6920
def oPO : Nat := 7424

/-- Lane `j` of the fourth state: of the padded block of `σ ‖ N`, with `σ` at
`scratch + os` and lane 4 (`N` and SHAKE's suffix) in `r9`. -/
def plane (os j : Nat) : List Instr :=
  if j < 4 then [.mov .rax (.mem (at_ .rbx (os + 8 * j))), .store (at_ .rbx (32 * j + 24)) .rax]
  else if j = 4 then [.store (at_ .rbx (32 * 4 + 24)) .r9]
  else if j = 16 then [.movImm64 .rax 0x8000000000000000#64, .store (at_ .rbx (32 * 16 + 24)) .rax]
  else [.alu32 .xor .rax (.reg .rax), .store (at_ .rbx (32 * j + 24)) .rax]

/-- The fourth state: the padded block of `σ ‖ N`. -/
def pload (os : Nat := oPS) : List Instr := (List.range 25).flatMap (plane os)

/-- The first 128 bytes of the fourth state to `r8`, `r8` to the next
output and `r9` to the next `N`. -/
def pext : List Instr :=
  ((List.range 16).flatMap fun i => [.mov .rax (.mem (at_ .rbx (32 * i + 24))), .store (at_ .r8 (8 * i)) .rax]) ++
    [.alu .add .r8 (.imm 128), .alu .add .r9 (.imm 1)]

/-- A squeeze with an output of `PRF₂` in the fourth state. -/
def squeezeP (fast : Bool := false) (sq : Prog isa := squeeze fast) (os : Nat := oPS) : Prog isa :=
  .seq (.block (pload os)) (.seq sq (.block pext))

/-- Three entries of the matrix, with 16-bit coefficients, and `PRF₂(σ, N₀)`,
`PRF₂(σ, N₀ + 1)` and `PRF₂(σ, N₀ + 2)`, one in each of the three squeezes, to
`scratch + oPO + 128 i`, from `0x1f00 + N₀` in `r9`. -/
def sampleP (fast : Bool) (sq : Prog isa := squeeze fast)
    (tl : Prog isa := sampleTail fast true sq) : Prog isa :=
  .seq (.block (pro ++ rcTable .rbx (oRc / 32) ++ absorb4 ++
      [.mov .r8 (.reg .rbx), .alu .add .r8 (.imm (BitVec.ofNat 32 oPO))]))
    (.seq (blocks oBuf 168 3 (squeezeP fast sq)) tl)

/-! ## `G`, and outputs of `PRF₂` of its result

`sampleG` is `sampleP` but for the first of the three squeezes, in which the
fourth state computes `G(m)` (SHA3-512, rate 72) of the 64 bytes at
`scratch + oPS`: `(K, r)`, 64 bytes, at `scratch + oPO`. The two others compute
`PRF₂(r, N₀ + 1)` and `PRF₂(r, N₀ + 2)`. -/

/-- Lane `j` of the fourth state: of the padded block of `G`'s input. -/
def gplane (j : Nat) : List Instr :=
  if j < 8 then [.mov .rax (.mem (at_ .rbx (oPS + 8 * j))), .store (at_ .rbx (32 * j + 24)) .rax]
  else if j = 8 then [.movImm64 .rax 0x8000000000000006#64, .store (at_ .rbx (32 * 8 + 24)) .rax]
  else [.alu32 .xor .rax (.reg .rax), .store (at_ .rbx (32 * j + 24)) .rax]

/-- The fourth state: the padded block of `G`'s input. -/
def gload : List Instr := (List.range 25).flatMap gplane

/-- A squeeze with `G` in the fourth state. -/
def squeezeG (fast : Bool := false) (sq : Prog isa := squeeze fast) : Prog isa :=
  .seq (.block gload) (.seq sq (.block pext))

/-- The three squeezes, the first with `G` and the others with `PRF₂` of its result. -/
def squeezesG (fast : Bool := false) (sq : Prog isa := squeeze fast) : Prog isa :=
  .seq (blocks oBuf 168 1 (squeezeG fast sq)) (blocks (oBuf + 168) 168 2 (squeezeP fast sq (oPO + 32)))

/-- Three entries of the matrix, with 16-bit coefficients, `(K, r) = G` of the 64 bytes at
`scratch + oPS` to `scratch + oPO`, and `PRF₂(r, N₀ + 1)` and `PRF₂(r, N₀ + 2)` to
`scratch + oPO + 128` and `+ 256`, from `0x1f00 + N₀` in `r9`. -/
def sampleG (fast : Bool) (sq : Prog isa := squeeze fast)
    (tl : Prog isa := sampleTail fast true sq) : Prog isa :=
  .seq (.block (pro ++ rcTable .rbx (oRc / 32) ++ absorb4 ++
      [.mov .r8 (.reg .rbx), .alu .add .r8 (.imm (BitVec.ofNat 32 oPO))]))
    (.seq (squeezesG fast sq) tl)

/-! ## `PRF₂` in three states, and `J` in the fourth

`prfJ(scratch = rdx)` computes nine outputs of `PRF₂` while it absorbs three blocks
of `J`'s input (SHAKE256, rate 136), as `sampleH` does `H`'s: before
each of three squeezes, each of the first three states is overwritten with the padded
block of `r ‖ N`, for `N` from 0 on. The output for `N = 3 i + k` is the first
128 bytes of the block of state `k` from squeeze `i`. -/

/-- `r` (32 bytes), in the scratch space, after the sponge's blocks. -/
def oPJ : Nat := 7328

/-- Lane `j` of the first three states: of the padded blocks of `r ‖ N`, with lane 4 in `r9`. -/
def plane3 (j : Nat) : List Instr :=
  if j < 4 then .mov .rax (.mem (at_ .rbx (oPJ + 8 * j))) :: (List.range 3).map fun k => .store (at_ .rbx (32 * j + 8 * k)) .rax
  else if j = 4 then (List.range 3).flatMap fun k => [.store (at_ .rbx (32 * 4 + 8 * k)) .r9, .alu .add .r9 (.imm 1)]
  else (if j = 16 then .movImm64 .rax 0x8000000000000000#64 else .alu32 .xor .rax (.reg .rax)) ::
    (List.range 3).map fun k => .store (at_ .rbx (32 * j + 8 * k)) .rax

/-- Nine outputs of `PRF₂`, and three blocks of `J`'s sponge. -/
def prfJ (fast : Bool) (sq : Prog isa := squeeze fast) : Prog isa :=
  .seq (.block (pro ++ rcTable .rbx (oRc / 32) ++ hload ++
      ([.mov .r8 (.reg .rbx), .alu .add .r8 (.imm (BitVec.ofNat 32 oHB)), .mov32 .r9 (.imm 0x1f00)] : List Instr)))
    (.seq (blocks oBuf 168 3 (.seq (.block ((List.range 25).flatMap plane3)) (squeezeH fast sq)))
      (.block (hsave ++ ([.vop .vzeroupper] : List Instr) ++ epi)))

/-! ## The samplers as emitted

They call `squeezeCall`, and those of three seeds `tailCall`. With `c`, for `fast`, they are the
ones of CPUs with AVX512_VBMI2 (`Sample4.cbody`), named `_vbmi2`. -/

/-- `fin4` with AVX-512 and 16-bit coefficients, as a call of a function,
which `vg_mlkem16_sample_ntt4_avx512` and `Sample8.fin` share. -/
def finCall (c : Bool := false) : Prog isa :=
  .call (bif c then "vg_mlkem16_sample_fin_vbmi2" else "vg_mlkem16_sample_fin_avx512") (fin4 true true (squeezeCall true) c)

/-- `vg_mlkem16_sample_ntt4_avx2` and `_avx512`, or with `c` `_vbmi2`. -/
def ntt4C (fast : Bool) (c : Bool := false) : Prog isa :=
  sampleNTT4Avx2 fast true (squeezeCall fast) (bif fast then finCall c else fin4 fast true (squeezeCall fast) c)

/-- `vg_mlkem16_sample_hash_avx2` and `_avx512`. -/
def sampleHC (fast : Bool) (c : Bool := false) : Prog isa := sampleH fast true (squeezeCall fast) (tailCall fast c)

/-- `vg_mlkem16_sample_hash2_avx2` and `_avx512`, for `m = 2`. -/
def sampleHMC (fast : Bool) (m : Nat) (c : Bool := false) : Prog isa := sampleHM fast m (squeezeCall fast) (tailCall fast c)

/-- `vg_mlkem16_sample_prf_avx2` and `_avx512`. -/
def samplePC (fast : Bool) (c : Bool := false) : Prog isa := sampleP fast (squeezeCall fast) (tailCall fast c)

/-- `vg_mlkem16_sample_g_avx2` (and its code with AVX-512, which no caller has). -/
def sampleGC (fast : Bool) (c : Bool := false) : Prog isa := sampleG fast (squeezeCall fast) (tailCall fast c)

end VG.Impl.MlKem.X86_64.Sample4
