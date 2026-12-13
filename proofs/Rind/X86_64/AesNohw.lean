module
public import Rind.X86_64.Symmetric.Funs
public import Rind.AesSbox
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd
set_option linter.dupNamespace false

/-!
# The SSE2 bitsliced AES circuits

At bit `8 * k + i` the eight registers hold one byte, byte `k` of block
`i`. Project the Boolean gates onto that bit before comparing the circuit
with the S-box, so one check covers every position.
-/

namespace rind.x86_64.symmetric.low.x86_64.aes_nohw

/-- The eight bits stored in the same position of the eight words. -/
def Batch.byte (b : Batch) (p : Nat) : BitVec 8 :=
  bsByte b.w.val[0]! b.w.val[1]! b.w.val[2]! b.w.val[3]! b.w.val[4]! b.w.val[5]! b.w.val[6]! b.w.val[7]! p

/-- An in-bounds read of one bit plane. -/
theorem index_word (a : Std.Array core.core_arch.x86.__m128i 8#usize) (k : Usize) (hk : k.val < 8) :
    a.index_usize k = ok a.val[k.val]! := by
  have h := Array.index_usize_spec a k (by simpa using hk)
  rw [getElem!_pos a.val k.val (by simpa using hk)]
  revert h; cases a.index_usize k <;> simp_all

private theorem not_eq (a : BitVec 128) : word.not a = ok (~~~a) := by
  simp only [word.not, core.core_arch.x86.sse2._mm_set1_epi32, ofLanes32,
    show ((-1)#i32).bv = 0xffffffff#32 from rfl, bind_ok, core.core_arch.x86.sse2._mm_xor_si128]
  congr 1
  bv_decide

/- Eliminate the array accesses before bit-blasting. The projection can
occur at both `__m128i` and its definition `BitVec 128`. -/
local macro "project_bits " b:ident " at " p:ident : tactic => `(tactic| (
  generalize ($b).w.val[0]!.getLsbD $p = x0
  generalize ($b).w.val[1]!.getLsbD $p = x1
  generalize ($b).w.val[2]!.getLsbD $p = x2
  generalize ($b).w.val[3]!.getLsbD $p = x3
  generalize ($b).w.val[4]!.getLsbD $p = x4
  generalize ($b).w.val[5]!.getLsbD $p = x5
  generalize ($b).w.val[6]!.getLsbD $p = x6
  generalize ($b).w.val[7]!.getLsbD $p = x7))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The forward S-box at any position, against all 256 values in FIPS 197. -/
theorem sub_bytes_spec (b : Batch) :
    sub_bytes b ⦃ r => ∀ p < 128, r.byte p = sbox (b.byte p) ⦄ := by
  unfold sub_bytes
  simp (disch := simp) only [index_word b.w, UScalar.ofNatCore_val_eq, bind_ok]
  simp only [not_eq, word.xor, word.and, core.core_arch.x86.sse2._mm_xor_si128,
    core.core_arch.x86.sse2._mm_and_si128, bind_ok, WP.spec_ok]
  intro p hp
  rw [sbox_eq_tree]
  simp only [Batch.byte, bsByte, Std.Array.make, Std.Array.from_val, List.getElem!_cons_succ,
    List.getElem!_cons_zero, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not, hp,
    decide_true, Bool.true_and]
  project_bits b at p
  unfold sboxTree
  bv_decide

/-- The inverse affine map on each byte of the bitsliced state. -/
theorem inv_affine_spec (b : Batch) :
    sub_bytes_inv_affine b ⦃ r => ∀ p < 128, r.byte p = invAffine (b.byte p) ⦄ := by
  unfold sub_bytes_inv_affine
  simp (disch := simp) only [index_word b.w, UScalar.ofNatCore_val_eq, bind_ok, not_eq, word.xor,
    core.core_arch.x86.sse2._mm_xor_si128, WP.spec_ok]
  intro p hp
  simp only [Batch.byte, bsByte, Std.Array.make, Std.Array.from_val, List.getElem!_cons_succ,
    List.getElem!_cons_zero, BitVec.getLsbD_xor, BitVec.getLsbD_not, hp, decide_true, Bool.true_and, invAffine]
  project_bits b at p
  bv_decide

/-- The two inverse affine maps around the forward circuit implement InvSubBytes. -/
theorem inv_sub_bytes_spec (b : Batch) :
    inv_sub_bytes b ⦃ r => ∀ p < 128, r.byte p = invSbox (b.byte p) ⦄ := by
  unfold inv_sub_bytes
  apply WP.spec_bind (inv_affine_spec b)
  intro x hx
  apply WP.spec_bind (sub_bytes_spec x)
  intro y hy
  apply WP.spec_mono (inv_affine_spec y)
  intro z hz p hp
  rw [hz p hp, hy p hp, hx p hp, invSbox_eq_invAffine]

end rind.x86_64.symmetric.low.x86_64.aes_nohw
