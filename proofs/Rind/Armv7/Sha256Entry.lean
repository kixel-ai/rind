import Rind.Armv7.Blockwise
import Rind.S2nSha256
open Aeneas Aeneas.Std Result rind.spec

/-!
# SHA-256 compression on armv7 with the crypto extension

`SHA256_BLOCK_DATA_ORDER_HW_SUBROUTINE_CORRECT` in
`proofs/hol-light/armv7/sha256_armv4.ml` proves that the crypto-extension
routine computes s2n-bignum's FIPS 180-4 block function. `admin/prove hol-light
armv7` checks the theorem against the bytes in rind's release build.

The restatement trusts that the wrapper passes the state, data, and block
count in the theorem's registers. The mutable state and message slice
borrow live Rust objects, which do not wrap or overlap the code. A slice
spans at most `isize::MAX` bytes on armv7, so its block count times 64
fits in 32 bits. The call sets LR to an A32 or Thumb return address.
The theorem proves functional correctness. Its constant-time proof is
tracked in the remaining SHA-256 quest.
-/

namespace rind.armv7

/-- The crypto-extension subroutine adds at least one whole block, reading
message words big-endian and state words little-endian. -/
@[step]
axiom sha256_block_data_order_hw_spec (token : low.arm.cpu.HaveCryptoExt)
    (state : Std.Array U32 8#usize) (blocks : Slice U8)
    (hm : blocks.length % 64 = 0) (hn : blocks.length ≠ 0) (hlen : blocks.length < 2 ^ 32) :
    low.arm.sha_armv4.sha256_compress_hw token state blocks ⦃ r =>
      words r.val = s2n.hashBlocks
        (fun i => rind.spec.words (((bv blocks.val).drop (64 * i)).take 64))
        (words state.val) (blocks.length / 64) ⦄

/-- The SHA-256 dispatch compresses the blocks when the CPU has the crypto extension. -/
theorem sha256_compress_blocks_spec
    (hw : ∃ token, low.arm.cpu.HaveCryptoExt.check = ok (some token))
    (state : Std.Array U32 8#usize) (blocks : Slice U8)
    (hm : blocks.length % 64 = 0) (hlen : blocks.length < 2 ^ 32) :
    low.arm.sha_armv4.sha256_compress_blocks state blocks ⦃ r =>
      words r.val = (rind.spec.blocks 64 (bv blocks.val)).foldl sha256.compress (words state.val) ⦄ := by
  obtain ⟨token, ht⟩ := hw
  unfold low.arm.sha_armv4.sha256_compress_blocks
  step*
  · have he : blocks.val = [] := by
      rw [← List.length_eq_zero_iff]
      simp_all
    rw [he, show bv ([] : List U8) = [] from rfl, blocks_nil]
    simp
  · rw [ht]
    step with sha256_block_data_order_hw_spec as ⟨r, hr⟩
    rw [hr]
    simpa [bv] using s2n.hashBlocks_eq (words state.val) (by simp [words]) (bv blocks.val)

end rind.armv7
