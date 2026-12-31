module
public import Rind.X86_64.AsmLayout
public import RindIsa.X86_64.ChaCha20Ssse3
public import Rind.BytesLayout
public import Rind.MemoryBytes
public import Rind.Exec.Rfc8439
public import Rind.ExecBytes
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.spec Rind.X86_64.ChaCha20Ssse3
namespace rind.x86_64.chacha20ssse3

abbrev V := BitVec 128
abbrev Words := List chacha20.Word

/-- Execution up to the destination label, retaining the concrete state
before stack release so the frame can distinguish writes from deallocation. -/
inductive Path : Label → Label → S → S → Prop
  | edge {l dst s u t b} : Exec I (piece l).1 s t u →
      (piece l).2.next u = some (b, some dst) → Path l dst s u
  | trans {l j dst s u v} : Path l j s u → Path j dst u v → Path l dst s v

def sp (s : S) := s.vg.gpr .rsp
def buf (s : S) := s.vg.gpr .rdi

def dataR (s : S) (n : Nat) : Region := ⟨buf s,n⟩

def len (s : S) := (s.vg.gpr .rdx).toNat
def stack (s : S) : Region := ⟨sp s - 328,336⟩
def keyLo (s : S) := s.vg.mem.readW (s.vg.gpr .rcx) 128
def keyHi (s : S) := s.vg.mem.readW (s.vg.gpr .rcx + 16) 128
def ctrNonce (s : S) := s.vg.mem.readW (s.vg.gpr .r8) 128
def fourWords (v : V) : Words := [dword v 0,dword v 1,dword v 2,dword v 3]
def keyWords (s : S) := fourWords (keyLo s) ++ fourWords (keyHi s)
def nonceWords (s : S) := (fourWords (ctrNonce s)).drop 1
def counter (s : S) := dword (ctrNonce s) 0

def keyBytes (s : S) := (keyWords s).flatMap BitVec.toLEBytes
def nonceBytes (s : S) := (nonceWords s).flatMap BitVec.toLEBytes

end rind.x86_64.chacha20ssse3
