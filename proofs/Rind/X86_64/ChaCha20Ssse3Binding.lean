module
public import RindIsa.Proven.X86_64.ChaCha20
public import Rind.AssemblyAxiom
public import Rind.Abi
public import VerifiedGarbage.TCB.X86_64.Target
public import Rind.X86_64.ChaCha20.FunsExternal
public import Rind.X86_64.ChaCha20Ssse3Layout

-- quote: rind/src/low/x86_64/chacha20.rs|unsafe fn cipher_ssse3_4x(
/-!
```rust
unsafe fn cipher_ssse3_4x(
    _: HaveSsse3,
    key: &[u32; 8],
    counter_nonce: &[u32; 4],
    buffer: &mut [u8],
) {
    let io = buffer.as_mut_ptr();
    // SAFETY: `buffer` is `buffer.len()` readable and writable bytes, at least one as
    // the caller ensures, which the routine allows to alias exactly, and
    // `key` and `counter_nonce` are 8 and 4 words. The token proves the
    // `ssse3` cpu feature. Its 32-bit counter adds the block index mod 2^32,
    // so it wraps once the counter plus the blocks passes 2^32, which can be
    // before 2^32 blocks. Callers rule that out with `check_counter`, apart
    // from the nonempty check above. That bounds the blocks that supply
    // output, not the ones computed: the routine's fourth lane may wrap past
    // the last block, whose keystream nothing reads.
    unsafe {
        asm_call!(unsafe extern "sysv64" chacha20_ctr32_ssse3_4x(io, io, buffer.len(), key, counter_nonce))
    }
}

```
-/

@[expose] public section

open Aeneas Aeneas.Std Rind.AssemblyAxiom VG VG.X86_64
open rind.spec rind.x86_64.asm Rind.X86_64.ChaCha20Ssse3

namespace rind.x86_64.chacha20ssse3
open rind.x86_64.chacha20

/-- The two aliases of the mutable slice have distinct System V registers. -/
def wrapperCall (token : low.x86_64.cpu.HaveSsse3) (key : Std.Array U32 8#usize)
    (counter_nonce : Std.Array U32 4#usize) (buffer : Slice U8) :=
  low.x86_64.chacha20.cipher_ssse3_4x token key counter_nonce buffer

/-- Read a 16-byte operand from the exact prefix registered for the symbol. -/
def literalAt (s : S) (table : String × String × List (BitVec 64)) (i : Nat) : Prop :=
  let (sym, _, words) := table
  let p := s.vg.syms sym + BitVec.ofNat 64 (8*i)
  let v := words[i+1]! ++ words[i]!
  p.toNat % 16 = 0 ∧ ⟨p,16⟩ ∈ s.vg.rd ∧ s.vg.mem.readW p 128 = v ∧
    (stack s).Disjoint ⟨p,16⟩ ∧ (dataR s (len s)).Disjoint ⟨p,16⟩

/-- The call borrows the arrays and one unique slice. The slice is separate
from the frame and the read-only statics. The linker supplies both symbols
and the ABI supplies the stack alignment and the eight-byte return address. -/
def binding (dst src count keyReg ctrReg : Reg) (_token : low.x86_64.cpu.HaveSsse3)
    (key : Std.Array U32 8#usize) (counter_nonce : Std.Array U32 4#usize) (buffer : Slice U8)
    (s u : S) (r : Slice U8) : Binding :=
  let addr := s.vg.gpr
  let n := (addr count).toNat
  let frame := (⟨addr .rsp - 328,336⟩ : Region)
  let data := (⟨addr dst,n⟩ : Region)
  let a := s.vg.mem.readW (addr keyReg) 128
  let b := s.vg.mem.readW (addr keyReg + 16) 128
  let c := s.vg.mem.readW (addr ctrReg) 128
  let words (v : V) := [dword v 0,dword v 1,dword v 2,dword v 3]
  { entry := [addr src = addr dst, ∃ rest, s.vg.wr = ⟨addr .rsp,8⟩ :: rest ∧ data ∈ rest,
      ⟨addr keyReg,32⟩ ∈ s.vg.rd, ⟨addr ctrReg,16⟩ ∈ s.vg.rd,
      s.lo.toNat + 328 ≤ (addr .rsp).toNat, (addr .rsp).toNat % 16 = 8, frame.Disjoint data,
      literalAt s tables[0]! 0, literalAt s tables[0]! 2, literalAt s tables[0]! 4,
      literalAt s tables[1]! 4, literalAt s tables[1]! 6]
    frame := [(∃ w, Path .start .done s w ∧ Exec I (.block [.leaRsp (m .r9 0)]) w [] u ∧
        abi.Outside [⟨addr .rsp - 328,320⟩,data] s.vg.mem w.vg.mem),
      abi.Outside [⟨addr .rsp - 328,328⟩,data] s.vg.mem u.vg.mem,
      abiPreserved s.vg u.vg, u.vg.wr = s.vg.wr, u.vg.rd = s.vg.rd]
    reads := [⟨Nat,len s,n,buffer.length⟩,
      ⟨_,keyBytes s,(words a ++ words b).flatMap BitVec.toLEBytes,vg.wordBytes key.val⟩,
      ⟨_,counter s,dword c 0,counter_nonce.val[0]!.bv⟩,
      ⟨_,nonceBytes s,((words c).drop 1).flatMap BitVec.toLEBytes,vg.wordBytes (counter_nonce.val.drop 1)⟩,
      ⟨_,rind.memoryBytes s.vg.mem (buf s) (len s),rind.memoryBytes s.vg.mem (addr dst) n,bvs buffer.val⟩,
      ⟨_,rind.memoryBytes u.vg.mem (buf s) (len s),rind.memoryBytes u.vg.mem (addr dst) n,bvs r.val⟩]
    premises := [buffer.length < 2 ^ 63]
    pub := ([dst,src,count,keyReg,ctrReg,.rsp].map fun reg => ⟨_,addr reg⟩) ++
      [⟨_,s.vg.syms rotName⟩,⟨_,s.vg.syms zeroName⟩] }

end rind.x86_64.chacha20ssse3
