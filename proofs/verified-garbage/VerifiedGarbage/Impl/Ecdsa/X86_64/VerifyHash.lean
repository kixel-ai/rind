module

public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.TCB.X86_64.Isa
public import VerifiedGarbage.Impl.StackScratch.X86_64

/-!
# ECDSA verification of the hash function's output on x86-64

`vg_ecdsa_<curve>_verify(public, digest, digest_len, sig, scratch) -> eax`
(`Instance.verifyHashContract`, `Spec/Ecdsa/Verify/Generic.lean`): in a
frame of `bufBytes` bytes on the stack (`withStackScratch`, the buffer's
address in `r9`), the `len` bytes of the hash that the verification of a
curve takes (`Proof.Ecdsa.Verify.fixedDigest`), then that verification,
`core`, run with them in place of the hash (`hashed`), as on RISC-V
(`Impl/Ecdsa/RISCV64/VerifyHash.lean`):

1. if `digest_len ≥ len`, the hash's leftmost `len` bytes copied to the
   buffer (`copyLong`, then `copyLoop`);
2. otherwise 72 zero bytes stored (`zeros`, then `zeroLoop`), and the hash
   copied to the `len - digest_len` bytes after the buffer's start
   (`copyLoop`, if `digest_len` is not zero); for a curve whose `n` has 7
   bits fewer than `8 len` (`wide`, P-521), the `len + 1` bytes then shifted
   right by one bit (`shiftBytes`, then `shiftLoop`);
3. `core`'s arguments: `public` stays in `rdi`, the buffer goes to `rsi`,
   `sig` to `rdx` and `scratch` to `rcx`.

The hash, its length and the pointers are public, so the branches and the
loops may depend on them. Each part is a loop, a byte at a time: unrolled,
the conversion was 555 to 2515 bytes of every verification's code.
-/

@[expose] public section

namespace VG.Impl.Ecdsa.X86_64.VerifyHash

open VG.X86_64

/-- The frame's bytes: the return address's 8, then the buffer's 80. -/
def bufBytes : Nat := 88

/-- `[r + d]`. -/
def at_ (r : Reg) (d : Nat) : MemOp := { base := r, disp := (d : Int) }

/-- Copy the `rdx ≥ 1` bytes at `rsi` to `r11`, a byte at a time. -/
def copyLoop : Prog isa :=
  .loop (.block [.movzx8 .r10 { base := .rsi }, .store8 { base := .r11 } .r10, .alu .add .rsi (.imm 1),
    .alu .add .r11 (.imm 1), .alu .sub .rdx (.imm 1)]) .ne

/-- The count and the destination of the copy of the hash's leftmost `len`
bytes (`copyLoop`) to the buffer. -/
def copyLong (len : Nat) : List Instr := [.mov .r11 (.reg .r9), .mov32 .rdx (.imm (BitVec.ofNat 32 len))]

/-- The byte stored by `zeroLoop` (`r10`) and its count (`r11`). -/
def zeros : List Instr := [.alu32 .xor .r10 (.reg .r10), .mov32 .r11 (.imm 72)]

/-- The `r11 ≥ 1` bytes from the buffer's start zero, from the last. -/
def zeroLoop : Prog isa :=
  .loop (.block [.alu .sub .r11 (.imm 1), .store8 { base := .r9, index := some .r11 } .r10]) .ne

/-- The first byte (`rsi`) and the count (`rdx`) of `shiftLoop` over the `len` bytes. -/
def shiftBytes (len : Nat) : List Instr := [.mov .rsi (.reg .r9), .mov32 .rdx (.imm (BitVec.ofNat 32 len))]

/-- Each of the `rdx ≥ 1` bytes from `rsi` becomes its low bit and the seven
high bits of the byte after it, through `r10` and `r11`. -/
def shiftLoop : Prog isa :=
  .loop (.block [.movzx8 .r10 { base := .rsi }, .movzx8 .r11 (at_ .rsi 1), .shift .shl .r10 7, .shift .shr .r11 1,
    .alu .add .r10 (.reg .r11), .store8 { base := .rsi } .r10, .alu .add .rsi (.imm 1), .alu .sub .rdx (.imm 1)]) .ne

/-- A hash shorter than `len` bytes: zeros, the hash after `len - digest_len`
of them, and, if `wide`, the shift. -/
def short (len : Nat) (wide : Bool) : Prog isa :=
  .seq (.block zeros) <| .seq zeroLoop <|
  .seq (.block [.mov .r11 (.reg .r9), .alu .add .r11 (.imm (BitVec.ofNat 32 len)),
    .alu .sub .r11 (.reg .rdx), .alu .test .rdx (.reg .rdx)]) <|
  .seq (.ite .e (.block []) copyLoop) <|
  if wide then .seq (.block (shiftBytes len)) shiftLoop else .block []

/-- The `len` bytes of the hash at `rsi` (`rdx` bytes) in the buffer at `r9`. -/
def convert (len : Nat) (wide : Bool) : Prog isa :=
  .seq (.block [.alu .cmp .rdx (.imm (BitVec.ofNat 32 len))]) <|
  .ite .b (short len wide) (.seq (.block (copyLong len)) copyLoop)

/-- The arguments of `core`: the buffer in `rsi`, `sig` in `rdx`, `scratch` in `rcx`. -/
def args : List Instr := [.mov .rsi (.reg .r9), .mov .rdx (.reg .rcx), .mov .rcx (.reg .r8)]

/-- The conversion, then `core` with the buffer for the hash. -/
def hashed (len : Nat) (wide : Bool) (core : Prog isa) : Prog isa :=
  .seq (convert len wide) (.seq (.block args) core)

/-- `vg_ecdsa_<curve>_verify`, with the buffer in a frame on the stack. -/
def verifyHash (len : Nat) (wide : Bool) (core : Prog isa) : Prog isa :=
  Impl.StackScratch.X86_64.withStackScratch bufBytes .r9 (hashed len wide core)

end VG.Impl.Ecdsa.X86_64.VerifyHash

namespace VG.Impl.Ecdsa.X86_64.VerifyHash.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (scrubAll)

/-- `vg_ecdsa_<curve>_verify`, with the verification `core` of a hash of `len` bytes, as emitted: its code, then its cleanup
of the `stack` bytes below `rsp` it uses (`bufBytes` and the core's 8, or 16 for a core whose calls call). -/
def verifyHash (len : Nat) (wide : Bool) (core : Prog isa) (stack : Nat := 96) : Prog isa :=
  scrubAll .sse 32 stack (_root_.VG.Impl.Ecdsa.X86_64.VerifyHash.verifyHash len wide core)

/-- `Fn.verifyHash` for a `core` with AVX2 instructions, clearing the upper halves of `ymm0`–`ymm15` too, as emitted: its code,
then its cleanup. -/
def verifyHashAvx (len : Nat) (wide : Bool) (core : Prog isa) (stack : Nat := 96) : Prog isa :=
  scrubAll .avx 32 stack (_root_.VG.Impl.Ecdsa.X86_64.VerifyHash.verifyHash len wide core)

/-- `Fn.verifyHash` for a `core` with EVEX instructions, clearing `zmm16`–`zmm31` too, as emitted: its code, then its cleanup. -/
def verifyHashEvex (len : Nat) (wide : Bool) (core : Prog isa) (stack : Nat := 96) : Prog isa :=
  scrubAll .evex 32 stack (_root_.VG.Impl.Ecdsa.X86_64.VerifyHash.verifyHash len wide core)

end VG.Impl.Ecdsa.X86_64.VerifyHash.Fn
