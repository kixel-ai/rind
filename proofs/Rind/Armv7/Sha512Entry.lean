module
public import Rind.Armv7.Blockwise
public import Rind.Armv7.Generated.HolLight
public import Rind.S2nSha512
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# SHA-512's block function on armv7

`low::arm::sha_armv4::sha512_compress_blocks` runs aws-lc's `sha512-armv4`
assembly: the NEON routine where the CPU has NEON, the integer one otherwise.
`SHA512_BLOCK_DATA_ORDER_NEON_SUBROUTINE_CORRECT` and
`SHA512_BLOCK_DATA_ORDER_NOHW_SUBROUTINE_CORRECT` in
`proofs/hol-light/armv7/sha512_armv4.ml` prove that the two routines in
rind's release build compute s2n-bignum's FIPS 180-4 spec,
`sha512_hash_blocks`. The wrapper contracts below follow from the generated
axioms over `Rind.S2nSha512`'s transliteration of that spec.
`sha512_compress_blocks_spec` proves the empty-input return and both arms of
the dispatch.

`Rind.Armv7.Sha512Context`, which `admin/prove` writes from x86_64's, takes
`RunsSha512` and the block function's contract from here, as x86_64's takes
them from `Rind.X86_64.AwsLc`.

The generated axioms check that the wrappers pass the arguments in the AAPCS
registers. Rust's borrows keep the mutable state and input disjoint. Each
occupies a contiguous region disjoint from the code and stack frame.
The NEON frame occupies 64 bytes below SP, the integer frame 752 bytes.
The state is 8-byte aligned, AAPCS aligns SP to 4 bytes, and `.align 5`
aligns K512 to 32 bytes. The return address comes from an A32 or T32 call.
A nonempty input contains at least one whole block, and the slice length
fits in 32 bits from `RunsSha512`'s bound on `Usize.max`.
`SHA512_BLOCK_DATA_ORDER_NOHW_SUBROUTINE_SAFE` also proves that the integer
routine's trace depends only on public values.
The NEON routine's trace is unproven.
-/

namespace rind.armv7

/-- `SHA512_BLOCK_DATA_ORDER_NEON_SUBROUTINE_CORRECT`: for `n` blocks, at
least one, whose `i`th block's `j`th word, read big-endian, is the `j`th word
of `m i`, the state's eight words, read little-endian, become
`sha512_hash_blocks m state n`. -/
@[step]
theorem sha512_block_data_order_neon_spec (t : low.arm.cpu.HaveNeon)
    (state : Std.Array U64 8#usize) (blocks : Slice U8)
    (hm : blocks.length % 128 = 0) (hn : blocks.length ≠ 0) (hlen : blocks.length < 2 ^ 32) :
    low.arm.sha_armv4.compress_neon t state blocks ⦃ r =>
      r.val.map (·.bv) = s2n.sha512.hashBlocks
        (fun i => (blockWords ((blocks.val.drop (128 * i)).take 128)).map (·.bv))
        (state.val.map (·.bv)) (blocks.length / 128) ⦄ := by
  apply WP.spec_mono (sha512_block_data_order_neon_spec_generated t state blocks hm hn hlen)
  intro r hr
  exact hr (s2n.sha512.length_hashBlocks _ _ (by simp) _)

/-- The integer subroutine compresses the same blocks on CPUs without NEON. -/
@[step]
theorem sha512_block_data_order_nohw_spec
    (state : Std.Array U64 8#usize) (blocks : Slice U8)
    (hm : blocks.length % 128 = 0) (hn : blocks.length ≠ 0) (hlen : blocks.length < 2 ^ 32) :
    low.arm.sha_armv4.compress_nohw state blocks ⦃ r =>
      r.val.map (·.bv) = s2n.sha512.hashBlocks
        (fun i => (blockWords ((blocks.val.drop (128 * i)).take 128)).map (·.bv))
        (state.val.map (·.bv)) (blocks.length / 128) ⦄ := by
  apply WP.spec_mono (sha512_block_data_order_nohw_spec_generated state blocks hm hn hlen)
  intro r hr
  exact hr (s2n.sha512.length_hashBlocks _ _ (by simp) _)

/-- The entry checks succeed, the CPU feature check returns, and lengths fit ARMv7 words. -/
def RunsSha512 : Prop :=
  (∃ e, low.entry.Entry.new_secret = ok e) ∧ low.entry.Entry.assert_held = ok () ∧
    (∃ o, low.arm.cpu.HaveNeon.check = ok o) ∧ Usize.max < 2 ^ 32

@[step]
theorem sha512_new_secret_spec (h : RunsSha512) : low.entry.Entry.new_secret ⦃ _ => True ⦄ := by
  obtain ⟨⟨e, he⟩, -⟩ := h
  simp [he]

/-- The entry guard is held, as `ct_equal` checks. -/
theorem RunsSha512.held (h : RunsSha512) : low.entry.Entry.assert_held = ok () := by
  obtain ⟨-, held, -, -⟩ := h
  exact held

@[step]
theorem assert_held_spec (h : RunsSha512) : low.entry.Entry.assert_held ⦃ _ => True ⦄ := by
  simp [h.held]

/-- The dispatch compresses whole blocks on either CPU tier and returns the state for none. -/
@[step]
theorem sha512_compress_blocks_spec (h : RunsSha512) (state : Std.Array U64 8#usize)
    (blocks : Slice U8) (hm : blocks.length % 128 = 0) :
    low.arm.sha_armv4.sha512_compress_blocks state blocks ⦃ r =>
      r.val = compress state.val blocks.val ⦄ := by
  obtain ⟨-, -, ⟨o, ho⟩, hword⟩ := h
  have hlen : blocks.length < 2 ^ 32 := by
    have h : blocks.len.val = blocks.length := by simp [Slice.len, Slice.length]
    scalar_tac
  have done (r : Std.Array U64 8#usize)
      (hr : r.val.map (·.bv) = s2n.sha512.hashBlocks
        (fun i => (blockWords ((blocks.val.drop (128 * i)).take 128)).map (·.bv))
        (state.val.map (·.bv)) (blocks.length / 128)) :
      r.val = compress state.val blocks.val := by
    apply s2n.sha512.map_bv_injective
    rw [hr, ← s2n.sha512.hashBlocks_eq state.val (by simp) blocks.val hm]
  unfold low.arm.sha_armv4.sha512_compress_blocks
  step*
  · simp_all [compress_short]
  · rw [ho]
    cases o with
    | some t =>
      step with sha512_block_data_order_neon_spec as ⟨r, hr⟩
      exact done r hr
    | none =>
      step with sha512_block_data_order_nohw_spec as ⟨r, hr⟩
      exact done r hr

end rind.armv7
