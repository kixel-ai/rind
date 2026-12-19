module
public import Aeneas
public import Rind.X86_64.AsmLayout
public import Rind.MemoryBytes
public import RindIsa.X86_64.ChaCha20Poly1305
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm Rind.X86_64.ChaCha20Poly1305
namespace rind.x86_64.chacha20poly1305asm.Entry

def stackBase (s : S) := s.vg.gpr .rsp - 368

def separate (a : Addr) (n : Nat) (b : Addr) (k : Nat) : Prop :=
  ∀ x, (x - a).toNat < n → ¬ (x - b).toNat < k

def input (s : S) := memoryBytes s.vg.mem (s.vg.gpr .rdi) (s.vg.gpr .rdx).toNat
def associated (s : S) := memoryBytes s.vg.mem (s.vg.gpr .rcx) (s.vg.gpr .r8).toNat
def keyIn (s : S) := memoryBytes s.vg.mem (s.vg.gpr .r9) 32
def nonceIn (s : S) := memoryBytes s.vg.mem (s.vg.gpr .r9+36#64) 12

def buf (s : S) : Region := ⟨s.vg.gpr .rdi,(s.vg.gpr .rdx).toNat⟩
def adRegion (s : S) : Region := ⟨s.vg.gpr .rcx,(s.vg.gpr .r8).toNat⟩
def dataRegion (s : S) : Region := ⟨s.vg.gpr .r9,48⟩
def static (s : S) : Region := ⟨s.vg.syms constsName,8 * consts.length⟩

structure Layout (s : S) : Prop where
  inplace : s.vg.gpr .rsi = s.vg.gpr .rdi
  space : s.lo.toNat + 368 ≤ (s.vg.gpr .rsp).toNat
  wr : s.vg.wr = [⟨s.vg.gpr .rsp,8⟩,buf s]
  rd : s.vg.rd = [adRegion s,dataRegion s,static s]
  counter : s.vg.mem.read (s.vg.gpr .r9+32#64) 4 = 0
  aligned : (s.vg.syms constsName).toNat % 32 = 0
  word : ∀ i < consts.length,
    s.vg.mem.readW (s.vg.syms constsName + BitVec.ofNat 64 (8*i)) 64 = consts[i]!
  frame : ∀ a ∈ [buf s,adRegion s,dataRegion s,static s], separate (stackBase s) 376 a.base a.len
  sep : separate (s.vg.syms constsName) (8 * consts.length) (buf s).base (buf s).len

def output (s t : S) := memoryBytes t.vg.mem (s.vg.gpr .rdi) (s.vg.gpr .rdx).toNat
def tag (t : S) := (t.vg.gpr .rdx ++ t.vg.gpr .rax).toLEBytes

def program (isSeal avx2 : Bool) : Prog I :=
  if avx2 then (if isSeal then sealAvx2 else openAvx2) else (if isSeal then sealSse else openSse)

end rind.x86_64.chacha20poly1305asm.Entry
