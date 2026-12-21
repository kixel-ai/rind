module

public import VerifiedGarbage.Impl.Sha3.X86_64.Stream
public import VerifiedGarbage.Impl.StackScratch.X86_64

/-!
# SHA-3 and SHAKE on x86-64: the functions of each instance

Each instance's functions are the sponge's (`Stream`), with the instance's
rate (and suffix) set in their code rather than passed: a block moves the
arguments into the registers the sponge's code takes them in, and sets the
rate (and suffix) as constants.

* `update rate (state = rdi, pos = rsi, data = rdx, len = rcx, scratch = r8)`
  runs `absorb(state, rate, pos, data, len, scratch)`.
* `xofFinalize rate (state = rdi, pos = rsi)` runs `pad(state, rate, pos,
  0x1f, scratch)` (SHAKE's suffix), with its working space on the stack
  (`withStackScratch`, which passes it in `rdx`).
* `xofSqueeze rate (state = rdi, pos = rsi, out = rdx, outlen = rcx)` runs
  `squeeze(state, rate, pos, out, outlen, scratch)`, with its working space
  on the stack (passed in `r8`, then moved up with the others, as
  `update`'s).
* `finalize rate len (state = rdi, pos = rsi, out = rdx)` (SHA-3) calls
  `pad(state, rate, pos, 0x06, scratch)` (SHA-3's suffix), then
  copies the fixed digest directly from the padded state, with its working space on
  the stack (`withStackScratch`, which passes it in `rcx`): 640 bytes for
  the calls, and two more words, where it saves `r12` and `rbp`, which keep
  `scratch` and `out` across the first call (`rdi`, which the sponge's
  functions never write, keeps `state`).
-/

@[expose] public section

namespace VG.Impl.Sha3.X86_64.Instances

open VG.X86_64
open VG.Impl.Sha3.X86_64 (at_)

/-- `update`'s arguments, moved up a register, and `rate` in `rsi`. -/
def updateArgs (rate : Nat) : List Instr :=
  [.mov .r9 (.reg .r8), .mov .r8 (.reg .rcx), .mov .rcx (.reg .rdx), .mov .rdx (.reg .rsi),
    .mov32 .rsi (.imm (BitVec.ofNat 32 rate))]

def update (c : Stream.Callee) (rate : Nat) : Prog isa := .seq (.block (updateArgs rate)) (Stream.absorbWith c)

/-- `absorb rate (state = rdi, pos = rsi, data = rdx, len = rcx)`: `update`,
with its working space `scratch` in a frame of 648 bytes on the stack, passed
in `r8` (`withStackScratch`), so that it is left in no memory of the caller's. -/
def absorb (c : Stream.Callee) (rate : Nat) : Prog isa :=
  Impl.StackScratch.X86_64.withStackScratch 648 .r8 (update c rate)

/-- SHAKE's `finalize`'s arguments, with the working space in `rdx`, moved to
`pad`'s: the working space to `r8`, `pos` to `rdx`, `rate` into `rsi` and
SHAKE's suffix into `rcx`. -/
def xofPadArgs (rate : Nat) : List Instr :=
  [.mov .r8 (.reg .rdx), .mov .rdx (.reg .rsi), .mov32 .rsi (.imm (BitVec.ofNat 32 rate)),
    .mov32 .rcx (.imm 0x1f)]

def xofFinalize (c : Stream.Callee) (rate : Nat) : Prog isa :=
  StackScratch.X86_64.withStackScratch 648 .rdx (.seq (.block (xofPadArgs rate)) (Stream.padWith c))

def xofSqueeze (c : Stream.Callee) (rate : Nat) : Prog isa :=
  StackScratch.X86_64.withStackScratch 648 .r8 (.seq (.block (updateArgs rate)) (Stream.squeezeWith c))

/-- Save `r12` and `rbp` in `scratch[640..656)`, keep `scratch` in `r12` and
`out` in `rbp`, and move the arguments to `pad`'s: `pos` to `rdx`, `rate`
into `rsi`, SHA-3's suffix into `rcx` and `scratch` into `r8`. -/
def finPadArgs (rate : Nat) : List Instr :=
  [.store (at_ .rcx 640) .r12, .store (at_ .rcx 648) .rbp, .mov .r12 (.reg .rcx),
    .mov .rbp (.reg .rdx), .mov .rdx (.reg .rsi), .mov32 .rsi (.imm (BitVec.ofNat 32 rate)),
    .mov32 .rcx (.imm 0x06), .mov .r8 (.reg .r12)]

/-- `squeeze`'s arguments: `state` is still in `rdi`, `rate` into `rsi`,
position 0, `out` (from `rbp`), `len` bytes, and `scratch` (from `r12`). -/
def finSqzArgs (rate len : Nat) : List Instr :=
  [.mov32 .rsi (.imm (BitVec.ofNat 32 rate)), .alu32 .xor .rdx (.reg .rdx), .mov .rcx (.reg .rbp),
    .mov32 .r8 (.imm (BitVec.ofNat 32 len)), .mov .r9 (.reg .r12)]

/-- Restore `rbp` and `r12`. -/
def finRestore : List Instr := [.mov .rbp (.mem (at_ .r12 648)), .mov .r12 (.mem (at_ .r12 640))]

/-- Copy the complete lanes of a fixed digest, without a squeezing loop. -/
def finCopyWords : Nat → List Instr
  | 0 => []
  | n + 1 => finCopyWords n ++
      [.mov .rax (.mem (at_ .rdi (8 * n))), .store (at_ .rbp (8 * n)) .rax]

/-- Copy a SHA-3 digest, including SHA3-224's four-byte final fragment. -/
def finCopy (len : Nat) : List Instr :=
  finCopyWords (len / 8) ++
    if len % 8 = 4 then
      [.mov32 .rax (.mem (at_ .rdi (8 * (len / 8)))),
       .store32 (at_ .rbp (8 * (len / 8))) .rax]
    else []

def finBody (c : Stream.Callee) (rate len : Nat) : Prog isa :=
  .seq (.block (finPadArgs rate)) <|
  .seq (Stream.padCall c) <|
  .seq (.block (finCopy len)) (.block finRestore)

def finalize (c : Stream.Callee) (rate len : Nat) : Prog isa :=
  StackScratch.X86_64.withStackScratch 664 .rcx (finBody c rate len)

end VG.Impl.Sha3.X86_64.Instances
