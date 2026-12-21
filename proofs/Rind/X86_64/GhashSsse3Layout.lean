module
public import Rind.X86_64.Ssse3Layout
public import RindIsa.X86_64.GhashSsse3
public import Rind.X86_64.Aes.Types
public import Rind.GhashSpec
@[expose] public section

namespace rind.x86_64.ssse3
open VG Rind.X86_64 Rind.X86_64.GhashSsse3 Rind.X86_64.Ssse3 rind.vale

/-- The two static rows checked against the emitted object. -/
def rev : Quad32 := reverseBytes[1]! ++ reverseBytes[0]!
def mask : Quad32 := low4Mask[1]! ++ low4Mask[0]!

/-- Memory, permissions, static addresses, and the registers outside the
SysV scratch set used by the routine. -/
def frame (s : State) : State :=
  { s with vg := { s.vg with
    gpr := fun r => match r with
      | .rax | .rcx | .rdx | .rsi => 0
      | _ => s.vg.gpr r
    cf := none, zf := none, sf := none, of := none
    xmm := fun r => match r with
      | .xmm0 | .xmm1 | .xmm2 | .xmm3 | .xmm4 | .xmm5 | .xmm6 | .xmm10 | .xmm11 => 0
      | _ => s.vg.xmm r } }

/-- The table base and the current position in the input. -/
structure Cursor where
  start : State
  table : Nat → Quad32
  data : Addr
  len : Addr

def Cursor.ptr (c : Cursor) (i : Nat) := c.start.vg.gpr .rsi + BitVec.ofNat 64 (16 * i)

def Cursor.Readable (c : Cursor) := ∀ i < 16, ReadRow c.start (c.ptr i) (c.table i)

/-- The successive unaligned input loads, in SP 800-38D byte order. -/
def Reads (s : State) (p : Addr) : List Quad32 → Prop
  | [] => True
  | b :: bs => s.vg.load128 p = some (reverseBytesQuad32 b) ∧ Reads s (p + 16) bs

/-- The inputs to the byte-checked SysV entry. The table and static rows
are aligned. The input and output need only be readable and writable. -/
structure Call (s : State) (table : Nat → Quad32) (y : Quad32) (bs : List Quad32) : Prop where
  xi : s.vg.load128 (s.vg.gpr .rdi) = some (reverseBytesQuad32 y)
  write : InRegions s.vg.wr (s.vg.gpr .rdi) 16
  tab : Cursor.Readable ⟨s, table, s.vg.gpr .rdx, s.vg.gpr .rcx⟩
  input : Reads s (s.vg.gpr .rdx) bs
  len : (s.vg.gpr .rcx).toNat = 16 * bs.length
  nonempty : bs ≠ []
  reverse : ReadRow s (s.vg.syms reverseName) rev
  lowMask : ReadRow s (s.vg.syms maskName) mask

/-- The one permitted write is the updated GHASH state in GCM byte order. -/
def store (s : State) (value : Quad32) : State :=
  { s with vg := { s.vg with mem := s.vg.mem.writeW (s.vg.gpr .rdi) (reverseBytesQuad32 value) } }

open Aeneas.Std rind.simd rind.x86_64.aes

/-- A 16-byte load of each row of Rust's transposed table. -/
def tableRow (t : low.x86_64.ghash_ssse3_x86_64.Ssse3Table) (i : Nat) : Quad32 :=
  loadBytes t.val[i]!.val

end rind.x86_64.ssse3
