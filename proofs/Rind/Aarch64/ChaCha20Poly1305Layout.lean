module
public import Aeneas
public import Rind.Aarch64.AsmLayout
public import Rind.MemoryBytes
public import RindIsa.AArch64.ChaCha20Poly1305
@[expose] public section

open VG VG.AArch64 rind.aarch64.asm Rind.AArch64.ChaCha20Poly1305
namespace rind.aarch64.chacha20poly1305asm

/-- Memory holding `consts` at `k`. -/
def ConstsAt (m : Mem) (k : Addr) : Prop := memoryBytes m k 64 = consts.flatMap BitVec.toLEBytes

/-- The message, sealed in place: `x2` bytes at `x0`. -/
def bufR (s : S) : Region := ⟨s.vg.gpr .x0, (s.vg.gpr .x2).toNat⟩
/-- The AAD: `x4` bytes at `x3`. -/
def adR (s : S) : Region := ⟨s.vg.gpr .x3, (s.vg.gpr .x4).toNat⟩
/-- The data block at `x5`: the key, the counter, and the nonce. -/
def dataR (s : S) : Region := ⟨s.vg.gpr .x5, 48⟩
/-- The data block's first 16 bytes, which the tag overwrites. -/
def tagR (s : S) : Region := ⟨s.vg.gpr .x5, 16⟩
/-- The constants. -/
def constsR (s : S) : Region := ⟨s.vg.syms constsName, 64⟩
/-- The 64 bytes below the stack pointer the routine saves `d8` to `d15` to. -/
def frameR (s : S) : Region := ⟨s.vg.sp - 64#64, 64⟩

/-- The key, at the data block's start. -/
def keyIn (s : S) : List (BitVec 8) := memoryBytes s.vg.mem (s.vg.gpr .x5) 32
/-- The nonce, after the key and the 32-bit counter. -/
def nonceIn (s : S) : List (BitVec 8) := memoryBytes s.vg.mem (s.vg.gpr .x5 + 36#64) 12
/-- The AAD. -/
def aadIn (s : S) : List (BitVec 8) := memoryBytes s.vg.mem (s.vg.gpr .x3) (s.vg.gpr .x4).toNat
/-- The message, or for open the ciphertext. -/
def msgIn (s : S) : List (BitVec 8) := memoryBytes s.vg.mem (s.vg.gpr .x0) (s.vg.gpr .x2).toNat

/-- The theorem's hypotheses: the output is the input (rind seals in place);
the data
block's counter is zero, as `Data::new` leaves it; the stack pointer is
16-byte aligned; the routine may read the AAD and the constants, and read
and write the message, the data block, and the frame; the frame overlaps
none of the others, nor the message the data block or the constants; and
the constants are at their symbol. The AAD may overlap the message or the
data block, since the routine reads it before it writes either. -/
structure Layout (s : S) : Prop where
  x1 : s.vg.gpr .x1 = s.vg.gpr .x0
  ctr : s.vg.mem.read (s.vg.gpr .x5 + 32#64) 4 = 0
  sp : s.vg.sp.toNat % 16 = 0
  rd : s.vg.rd = [adR s, constsR s]
  wr : s.vg.wr = [bufR s, dataR s, frameR s]
  frame : ∀ r ∈ [bufR s, adR s, dataR s, constsR s], r.Disjoint (frameR s)
  buf : ∀ r ∈ [dataR s, constsR s], (bufR s).Disjoint r
  consts : ConstsAt s.vg.mem (s.vg.syms constsName)

end rind.aarch64.chacha20poly1305asm
