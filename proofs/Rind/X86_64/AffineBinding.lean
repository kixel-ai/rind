module
public import Rind.X86_64.Nist.AssemblyExternal
public import Rind.AssemblyAxiom
public import Rind.Spec.Nist
public import Rind.X86_64.FunsExternal
public import Rind.X86_64.AffineLayout


-- quote: rind/src/low/x86_64/ecp_nistz256.rs|fn affinex_call(
-- quote: rind/src/low/x86_64/ecp_nistz256.rs|fn affine_call(

/-!
```rust
fn affinex_call(p1: &mut [u64; 12], p2: &[u64; 8], _: HaveBmi2Adx) {
    // SAFETY: The token proves BMI2 and ADX. Both buffers have the required
    // sizes and the routine copies them before writing through the first pointer.
    unsafe {
        asm_call!(unsafe extern "sysv64" ecp_nistz256_point_add_affinex(&raw mut *p1, &raw mut *p1, p2))
    }
}

fn affine_call(p1: &mut [u64; 12], p2: &[u64; 8]) {
    // SAFETY: SSE2 is baseline. Both buffers have the required sizes and
    // the routine copies them before writing through the first pointer.
    unsafe {
        asm_call!(unsafe extern "sysv64" ecp_nistz256_point_add_affine(&raw mut *p1, &raw mut *p1, p2))
    }
}

```
-/


@[expose] public section

/-! The two checked System V calls have one mutable Jacobian argument,
passed twice, and one shared affine argument. The named static is the
16-byte aligned 200-byte POLY linked to both programs. -/

namespace rind.x86_64.affine
open Aeneas Aeneas.Std Rind.AssemblyAxiom VG VG.X86_64 rind.spec
open Rind.X86_64.Affine

def affineCall (p1 : Std.Array U64 12#usize) (p2 : Std.Array U64 8#usize) :=
  low.x86_64.ecp_nistz256.affine_call p1 p2

def affinexCall (p1 : Std.Array U64 12#usize) (p2 : Std.Array U64 8#usize) (token : low.x86_64.cpu.HaveBmi2Adx) :=
  low.x86_64.ecp_nistz256.affinex_call p1 p2 token

/-- Independent little-endian reading of four consecutive 64-bit limbs. -/
def fieldAt (m : Mem) (p : Addr) (offset : Nat) : Nat :=
  let a := if offset = 0 then p else p + BitVec.ofNat 64 offset
  (m.readW a 64).toNat + 2^64 * (m.readW (a + 8) 64).toNat +
    2^128 * (m.readW (a + 16) 64).toNat + 2^192 * (m.readW (a + 24) 64).toNat

def binding (dst jac aff : Reg) (p1 : Std.Array U64 12#usize) (p2 : Std.Array U64 8#usize)
    (s t : S) (r : Std.Array U64 12#usize) : Binding :=
  let p := s.vg.gpr dst
  let q := s.vg.gpr aff
  let sp := s.vg.gpr .rsp
  let k := s.vg.syms "POLY"
  let out (a : Addr) (n : Nat) := a.toNat + n ≤ 2^64 ∧ (a.toNat + n ≤ sp.toNat - 544 ∨ sp.toNat + 8 ≤ a.toNat)
  let xyz (m : Mem) := (fieldAt m p 0,fieldAt m p 32,fieldAt m p 64)
  { entry := [s.vg.gpr jac = p,
      ∃ rest, s.vg.wr = ⟨sp,8⟩ :: rest ∧ ⟨p,96⟩ ∈ rest,
      (⟨q,64⟩ : Region) ∈ s.vg.rd, (⟨k,200⟩ : Region) ∈ s.vg.rd,
      s.lo.toNat + 544 ≤ sp.toNat,sp.toNat + 8 ≤ 2^64,sp.toNat % 16 = 8,k.toNat % 16 = 0,
      out p 96,out q 64,out k 200,
      s.vg.mem.readW (k + 8) 64 = poly[1]! ∧ s.vg.mem.readW (k + 24) 64 = poly[3]! ∧
        load s.vg.mem (k + 128) = ⟨poly[16]!,poly[17]!,poly[18]!,poly[19]!⟩]
    frame := [∀ y, 96 ≤ (y - p).toNat → 544 ≤ (y - (sp - 544)).toNat → t.vg.mem y = s.vg.mem y,
      (∀ reg ∈ [.rbx,.rbp,.rsp,.r12,.r13,.r14,.r15], t.vg.gpr reg = s.vg.gpr reg) ∧
        t.vg.mem.readW sp 64 = s.vg.mem.readW sp 64 ∧ t.vg.mxcsr.extractLsb' 6 10 = s.vg.mxcsr.extractLsb' 6 10,
      t.vg.wr = s.vg.wr,t.vg.rd = s.vg.rd]
    reads := [⟨_,values (triple s.vg.mem p),xyz s.vg.mem,tripleNat p1.val⟩,
      ⟨_,pair s.vg.mem q,(fieldAt s.vg.mem q 0,fieldAt s.vg.mem q 32),pairNat p2.val⟩,
      ⟨_,values (triple t.vg.mem p),xyz t.vg.mem,tripleNat r.val⟩]
    premises := []
    pub := [⟨_,p⟩,⟨_,s.vg.gpr jac⟩,⟨_,q⟩,⟨_,sp⟩,⟨_,k⟩] }

def bindingX (dst jac aff : Reg) (p1 : Std.Array U64 12#usize) (p2 : Std.Array U64 8#usize)
    (_ : low.x86_64.cpu.HaveBmi2Adx) := binding dst jac aff p1 p2

end rind.x86_64.affine
