module
public import Rind.Abi
public import Rind.Aarch64.AesGcmModel
public import Rind.Aarch64.AesGcm192Layout
@[expose] public section

namespace rind.aarch64.gcm8x192
open Aeneas Aeneas.Std VG rind.simd rind.aarch64.asm rind.aarch64.aes
open low.aarch64.aes_gcm

/-- The wrapper passes the same address for input and output. The other
arguments are the original bytes and lanes of the supplied Rust objects. -/
structure Arguments (blocks : Slice (Std.Array U8 16#usize)) (tag ivec : Std.Array U8 16#usize)
    (keys : Std.Array core.core_arch.arm_shared.neon.uint8x16_t 13#usize)
    (htable : Std.Array core.core_arch.arm_shared.neon.uint64x2_t 12#usize) (s : S) : Prop where
  input : ∀ i < blocks.length, block s.vg.mem (s.vg.gpr .x0) i = loadBytes blocks.val[i]!.val
  xi : s.vg.mem.read (s.vg.gpr .x3) 16 = loadBytes tag.val
  ctr : s.vg.mem.read (s.vg.gpr .x4) 16 = loadBytes ivec.val
  keys : ∀ i < 13, block s.vg.mem (s.vg.gpr .x5) i = keys.val[i]!
  table : ∀ i < 12, block s.vg.mem (s.vg.gpr .x6) i = htable.val[i]!
  bits : s.vg.gpr .x1 = BitVec.ofNat 64 (128 * blocks.length)
  fit : (s.vg.gpr .x0).toNat + 16 * blocks.length < 2 ^ 64
  inPlace : s.vg.gpr .x2 = s.vg.gpr .x0
  sp : s.vg.sp.toNat % 16 = 0
  rd : s.vg.rd = [keysR s, tableR s]
  wr : s.vg.wr = [bufR s blocks.length, xiR s, ivecR s, frameR s]
  frame : ∀ r ∈ [bufR s blocks.length, xiR s, ivecR s, keysR s, tableR s], r.Disjoint (frameR s)
  buf : ∀ r ∈ [xiR s, ivecR s, keysR s, tableR s], (bufR s blocks.length).Disjoint r
  ivec : ∀ r ∈ [xiR s, tableR s], (ivecR s).Disjoint r

/-- Rust observes the blocks, tag and counter at their entry addresses. -/
def invocation (enc : Bool) (blocks : Slice (Std.Array U8 16#usize)) (tag ivec : Std.Array U8 16#usize)
    (keys : Std.Array core.core_arch.arm_shared.neon.uint8x16_t 13#usize)
    (htable : Std.Array core.core_arch.arm_shared.neon.uint64x2_t 12#usize) : abi.Call I KernelOut where
  rust := (if enc then aesv8_gcm_8x_enc_192 else aesv8_gcm_8x_dec_192) blocks tag ivec keys htable
  code := kernelProg enc
  entry := Arguments blocks tag ivec keys htable
  frame := fun s u => VG.AArch64.abiPreserved s.vg u.vg ∧ u.x29 = s.x29 ∧
    ∀ a, ¬ (bufR s blocks.length).Contains a 1 → ¬ (xiR s).Contains a 1 → ¬ (ivecR s).Contains a 1 →
      ¬ (frameR s).Contains a 1 → u.vg.mem a = s.vg.mem a
  output := fun s u r => r.1.length = blocks.length ∧
    (∀ i < blocks.length, loadBytes r.1.val[i]!.val = block u.vg.mem (s.vg.gpr .x0) i) ∧
    loadBytes r.2.1.val = u.vg.mem.read (s.vg.gpr .x3) 16 ∧
    loadBytes r.2.2.val = u.vg.mem.read (s.vg.gpr .x4) 16

end rind.aarch64.gcm8x192
