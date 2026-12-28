module
public import RindIsa.Proven.X86_64.Sha2
public import Rind.AssemblyAxiom
public import Rind.X86_64.FunsExternal
public import Rind.X86_64.Sha2Proof


-- quote: rind/src/low/x86_64/sha256.rs|unsafe fn compress_avx(
-- quote: rind/src/low/x86_64/sha256.rs|unsafe fn compress_ssse3(
-- quote: rind/src/low/x86_64/sha256.rs|unsafe fn compress_nohw(

/-!
```rust
unsafe fn compress_avx(state: &mut [u32; 8], blocks: &[u8], _token: super::cpu::HaveAvx) {
    // SAFETY: `blocks` is `blocks.len() / 64` readable blocks, and `_token`
    // proves AVX.
    unsafe {
        asm_call!(unsafe extern "sysv64" sha256_block_data_order_avx(state, blocks.as_ptr(), blocks.len() / 64))
    }
}

unsafe fn compress_ssse3(state: &mut [u32; 8], blocks: &[u8], _token: super::cpu::HaveSsse3) {
    // SAFETY: `blocks` is `blocks.len() / 64` readable blocks, and `_token`
    // proves SSSE3.
    unsafe {
        asm_call!(unsafe extern "sysv64" sha256_block_data_order_ssse3(state, blocks.as_ptr(), blocks.len() / 64))
    }
}

unsafe fn compress_nohw(state: &mut [u32; 8], blocks: &[u8]) {
    // SAFETY: `blocks` is `blocks.len() / 64` readable blocks.
    unsafe {
        asm_call!(unsafe extern "sysv64" sha256_block_data_order_nohw(state, blocks.as_ptr(), blocks.len() / 64))
    }
}

```
-/


@[expose] public section

open Aeneas Aeneas.Std Rind.AssemblyAxiom VG VG.X86_64 Rind.X86_64.Sha2
open rind.x86_64.asm rind.x86_64.sha2asm

namespace rind.x86_64.sha2Binding

/-!
The translated callers reject partial blocks and return before the assembly
call for zero blocks. `admin/assembly-wrapper-bindings` reads the remaining
call and its System V signature. The mutable borrow separates the state
from the input, the table and the callee's stack. The stack has room for
six saves, four arguments, the circular schedule and alignment padding.
User addresses on x86 end strictly below 2^64. The table is aligned to 64
bytes, and `admin/prove` compares the registered constants with the object.
-/

def abi (p : Path) (stateReg inputReg countReg : Reg) (stride : Nat)
    (readBlock : Mem → Addr → Block p) (before after : Block p) (blocks : Slice U8)
    (words : List U8 → Block p) (s u : S) : Binding :=
  let sp := s.vg.gpr .rsp
  let a := s.vg.gpr stateReg
  let b := s.vg.gpr inputReg
  let n := (s.vg.gpr countReg).toNat
  let base := s.vg.syms p.name
  let width := stride / 16
  let state : Region := ⟨a, 8*width⟩
  let input : Region := ⟨b, stride*n⟩
  let table : Region := ⟨base, 608⟩
  let ret : Region := ⟨sp, 8⟩
  let bottom := (sp - 48 - (BitVec.ofNat 32 (stride+32)).signExtend 64) &&& (-64 : BitVec 32).signExtend 64
  let frame : Region := ⟨bottom, sp.toNat - bottom.toNat⟩
  let stateAt (m : Mem) := (List.range 8).map fun i =>
    m.readW (a + BitVec.ofNat 64 (width*i)) (8*p.bytes)
  let blockAt (i : Nat) := if i < n then readBlock s.vg.mem (b + BitVec.ofNat 64 (stride*i)) else []
  { entry := [b.toNat + stride*n < 2^64, ∃ lent, s.vg.wr = [⟨sp, lent⟩, state], s.vg.rd = [input, table],
      s.lo.toNat + stride + 143 ≤ sp.toNat, sp.toNat + 8 ≤ 2^64, base.toNat % 16 = 0,
      TableAt p s.vg.mem base, state.Disjoint frame, input.Disjoint frame, table.Disjoint frame,
      input.Disjoint state, table.Disjoint state, ret.Disjoint state]
    frame := [∀ x, ¬ state.Contains x 1 → ¬ frame.Contains x 1 → u.vg.mem x = s.vg.mem x,
      (∀ r ∈ [.rbx, .rbp, .rsp, .r12, .r13, .r14, .r15], u.vg.gpr r = s.vg.gpr r) ∧
        u.vg.mem.readW sp 64 = s.vg.mem.readW sp 64 ∧
        u.vg.mxcsr.extractLsb' 6 10 = s.vg.mxcsr.extractLsb' 6 10,
      u.vg.wr = s.vg.wr, u.vg.rd = s.vg.rd]
    reads := [⟨Nat, count s, n, blocks.length / stride⟩,
      ⟨Block p, snapshot (8*p.bytes) s.vg.mem (s.vg.gpr .rdi), stateAt s.vg.mem, before⟩,
      ⟨Block p, snapshot (8*p.bytes) u.vg.mem (s.vg.gpr .rdi), stateAt u.vg.mem, after⟩,
      ⟨Nat → Block p, inputBlocks p s, blockAt, fun i => if i < blocks.length / stride then
        words ((blocks.val.drop (stride*i)).take stride) else []⟩]
    premises := [blocks.length % stride = 0]
    pub := [⟨_, a⟩, ⟨_, b⟩, ⟨_, s.vg.gpr countReg⟩, ⟨_, sp⟩, ⟨_, base⟩] }

def read256 (m : Mem) (b : Addr) :=
  (List.range 16).map fun i => bswap32 (m.readW (b + BitVec.ofNat 64 (4*i)) 32)

def avxCall (state : Std.Array U32 8#usize) (blocks : Slice U8) (t : low.x86_64.cpu.HaveAvx) :=
  low.x86_64.sha256.compress_avx state blocks t

def ssse3Call (state : Std.Array U32 8#usize) (blocks : Slice U8) (t : low.x86_64.cpu.HaveSsse3) :=
  low.x86_64.sha256.compress_ssse3 state blocks t

def scalar256Call (state : Std.Array U32 8#usize) (blocks : Slice U8) :=
  low.x86_64.sha256.compress_nohw state blocks

def avxBinding (a b n : Reg) (stride : Nat) (state : Std.Array U32 8#usize)
    (blocks : Slice U8) (_ : low.x86_64.cpu.HaveAvx) (s u : S) (r : Std.Array U32 8#usize) :=
  abi .avx a b n stride read256 (state.val.map (·.bv)) (r.val.map (·.bv)) blocks
    (fun bytes => rind.spec.words (bytes.map (·.bv))) s u

def ssse3Binding (a b n : Reg) (stride : Nat) (state : Std.Array U32 8#usize)
    (blocks : Slice U8) (_ : low.x86_64.cpu.HaveSsse3) (s u : S) (r : Std.Array U32 8#usize) :=
  abi .ssse3 a b n stride read256 (state.val.map (·.bv)) (r.val.map (·.bv)) blocks
    (fun bytes => rind.spec.words (bytes.map (·.bv))) s u

def scalar256Binding (a b n : Reg) (stride : Nat) (state : Std.Array U32 8#usize)
    (blocks : Slice U8) (s u : S) (r : Std.Array U32 8#usize) :=
  abi .scalar256 a b n stride read256 (state.val.map (·.bv)) (r.val.map (·.bv)) blocks
    (fun bytes => rind.spec.words (bytes.map (·.bv))) s u

/-- Bind the table read by `TableAt` to the one checked against the object. -/
private def registered (p : Path) (moduleName symbol : String) : Prop :=
  let root := "rind::low::x86_64::" ++ moduleName ++ "::"
  (Rind.X86_64.functions.Sha2.filter (·.path == root ++ symbol)).map (·.statics) =
    [[(p.name, root ++ p.name, constants p)]]

example : registered .scalar256 "sha256" "sha256_block_data_order_nohw" := by rfl
example : registered .ssse3 "sha256" "sha256_block_data_order_ssse3" := by rfl
example : registered .avx "sha256" "sha256_block_data_order_avx" := by rfl

end rind.x86_64.sha2Binding
