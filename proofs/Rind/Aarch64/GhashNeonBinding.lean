module
public import RindIsa.AArch64.GhashNeon
public import Rind.Aarch64.AesBlockLayout
public import Rind.Aarch64.GhashNeonLayout
@[expose] public section

/-!
# AAPCS64 bindings for NEON GHASH

GHASH folds blocks into its accumulator in place.

```rust
#[repr(C, align(16))]
#[derive(Clone)]
pub(crate) struct NeonTable([u64; 2]);

unsafe fn init_asm(out: &mut NeonTable, h: &[u64; 2]) {
    // SAFETY: `out` and `h` have the layouts required by the imported routine.
    unsafe { asm_call!(unsafe extern "C" gcm_init_neon(out, h)) }
}

unsafe fn ghash_asm(xi: &mut [u8; 16], table: &NeonTable, input: &[[u8; 16]]) {
    // SAFETY: `input` is a non-empty whole-block slice and the routine permits in-place xi.
    unsafe {
        asm_call!(unsafe extern "C" gcm_ghash_neon(xi, table, input.as_ptr().cast(), size_of_val(input)))
    }
}

```
-/

open Aeneas Aeneas.Std VG rind.aarch64.asm rind.vale rind.simd rind.spec

namespace rind.aarch64.ghashNeon
open rind.aarch64.aes.low.aarch64.ghash_neon_armv8 Rind.AArch64.GhashNeon
open rind.aarch64.vpaes (Block)

/-- `NeonTable::new` passes its zeroed table at x0 and the key's words at x1. -/
def initCall (h : Std.Array U64 2#usize) : ArmPilot.Routine.SailCall NeonTable where
  rust := init_asm (Std.Array.repeat 2#usize 0#u64) h
  code := init
  entry s := InitPre s ∧ s.vg.mem.read (s.vg.gpr .x1) 16 = pair h
  frame s u := VG.AArch64.abiPreserved s.vg u.vg ∧ u.x29 = s.x29 ∧
    abi.Outside [⟨s.vg.gpr .x0, 16⟩] s.vg.mem u.vg.mem
  output s u r := pair r = u.vg.mem.read (s.vg.gpr .x0) 16

/-- The accumulator at x0, the table at x1, the masks the routine names,
and the byte count in x3 of the blocks at x2. -/
structure Arguments (xi : Block) (t : NeonTable) (bs : Slice Block) (s : S) : Prop where
  wr : InRegions s.vg.wr (s.vg.gpr .x0) 16
  xi : s.vg.mem.read (s.vg.gpr .x0) 16 = loadBytes xi.val
  table : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x1) 16
  key : s.vg.mem.read (s.vg.gpr .x1) 16 = pair t
  static : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.syms masksName) 32
  m1 : s.vg.mem.read (s.vg.syms masksName) 16 = mask12
  m2 : s.vg.mem.read (s.vg.syms masksName + 16) 16 = mask34
  input : Input (s.vg.rd ++ s.vg.wr) s.vg.mem (s.vg.gpr .x2) (bs.val.map fun b => blockBE b.val)
  count : (s.vg.gpr .x3).toNat = 16 * bs.length

def ghashCall (xi : Block) (t : NeonTable) (bs : Slice Block) :
    ArmPilot.Routine.SailCall Block where
  rust := ghash_asm xi t bs
  code := prog
  entry := Arguments xi t bs
  frame s u := VG.AArch64.abiPreserved s.vg u.vg ∧ u.x29 = s.x29 ∧
    abi.Outside [⟨s.vg.gpr .x0, 16⟩] s.vg.mem u.vg.mem
  output s u r := loadBytes r.val = u.vg.mem.read (s.vg.gpr .x0) 16

end rind.aarch64.ghashNeon
