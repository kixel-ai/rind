module
public import Rind.Armv7.Sha1Entry
public import Rind.Armv7.Sha256Entry
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

namespace rind.armv7

/-- The entry guards and feature checks return. Each slice the routines take
must fit armv7's 32-bit address space, which `Compresses` and the `Hash`
model's operations state per slice; the total hashed across calls can be
larger. -/
structure Sha256Blocks : Prop where
  entry : ∃ e, low.entry.Entry.new_secret = ok e
  held : low.entry.Entry.assert_held = ok ()
  crypto : ∃ t, low.arm.cpu.HaveCryptoExt.check = ok t
  neon : ∃ t, low.arm.cpu.HaveNeon.check = ok t

/-- SHA-1's block function rests on the same checks as SHA-256's. -/
abbrev Sha1Blocks : Prop := Sha256Blocks

private theorem compresses (hb : Sha256Blocks) :
    Compresses sha256.compress low.arm.sha_armv4.sha256_compress_blocks :=
  fun s b hl hlt => sha256_compress_blocks_spec hb.crypto hb.neon s b hl hlt

/-- The guarded block call in an incremental update. -/
theorem sha256_block_spec (hb : Sha256Blocks) :
    Compresses sha256.compress mid.sha2.Sha256State.compress := by
  intro s b hl hlt
  unfold mid.sha2.Sha256State.compress
  simpa [hb.held] using compresses hb s b hl hlt

private theorem compress_padded_spec (hb : Sha256Blocks) (P : List U8) (state : Std.Array U32 8#usize)
    (message : Slice U8) (length : Std.Array U8 8#usize)
    (hR : Absorbed sha256.compress sha256.H0 P state) (hm : message.length < 2 ^ 32) :
    low.arm.sha_armv4.sha256_compress_padded state message length ⦃ s =>
      Absorbed sha256.compress sha256.H0
        (P ++ message.val ++ [128#u8] ++ List.replicate (padZeros 64 8 message.length) 0#u8 ++
          length.val) s ⦄ := by
  unfold low.arm.sha_armv4.sha256_compress_padded
  step with split_tail_spec (N := 64#usize) (L := 8#usize) message (by decide) (by scalar_tac)
    (by decide) as ⟨bl, re, hs1, hs2, hs3, hs4⟩
  exact compress_tail_spec low.arm.sha_armv4.sha256_compress_blocks
    (Absorbed sha256.compress sha256.H0) (P.length + message.length + 9 + 64) (2 ^ 32 - 1)
    (fun p s b hR hl _ hs => by
      apply WP.spec_mono (compresses hb s b hl (by omega))
      intro s' hh
      exact absorbed_append hR hl hh)
    P message bl re length state hR (by decide) (by scalar_tac) (by decide)
    ⟨hs1, hs2, hs3, hs4⟩ (by
      have h64 : (64#usize).val = 64 := by simp
      have h8 : (8#usize).val = 8 := by simp
      have := padZeros_lt (64#usize).val (8#usize).val message.length (by omega)
      omega)
    (by decide) (by omega)

/-- Finishing compresses the padded message and encodes the state. -/
theorem sha256_finish_spec (hb : Sha256Blocks) (P : List U8) (state : Std.Array U32 8#usize)
    (message : Slice U8) (length : Std.Array U8 8#usize)
    (hR : Absorbed sha256.compress sha256.H0 P state) (hm : message.length < 2 ^ 32) :
    low.arm.sha_armv4.sha256_finish state message length ⦃ r =>
      bv r.val = sha256Finished P message.val length.val ⦄ := by
  unfold low.arm.sha_armv4.sha256_finish
  step with compress_padded_spec hb P state message length hR hm as ⟨s, hs⟩
  apply WP.spec_mono (sha256_digest_spec s)
  intro r hr
  rw [hr, hs.1]
  rfl

/-! ## SHA-1, as SHA-256 above -/

private theorem sha1_compresses (hb : Sha1Blocks) :
    Compresses sha1.compress low.arm.sha_armv4.sha1_compress_blocks := by
  exact fun s b hl hlt => sha1_compress_blocks_spec hb.crypto hb.neon s b hl hlt

/-- The guarded block call in an incremental update. -/
theorem sha1_block_spec (hb : Sha1Blocks) :
    Compresses sha1.compress mid.sha1.Sha1State.compress := by
  intro s b hl hlt
  unfold mid.sha1.Sha1State.compress
  simpa [hb.held] using sha1_compresses hb s b hl hlt

/-- SHA-1's padded last blocks. -/
theorem sha1_compress_padded_spec (hb : Sha1Blocks) (P : List U8) (state : Std.Array U32 5#usize)
    (message : Slice U8) (length : Std.Array U8 8#usize)
    (hR : Absorbed sha1.compress sha1.H0 P state) (hm : message.length < 2 ^ 32) :
    low.arm.sha_armv4.sha1_compress_padded state message length ⦃ s =>
      Absorbed sha1.compress sha1.H0
        (P ++ message.val ++ [128#u8] ++ List.replicate (padZeros 64 8 message.length) 0#u8 ++
          length.val) s ⦄ := by
  unfold low.arm.sha_armv4.sha1_compress_padded
  step with split_tail_spec (N := 64#usize) (L := 8#usize) message (by decide) (by scalar_tac)
    (by decide) as ⟨bl, re, hs1, hs2, hs3, hs4⟩
  exact compress_tail_spec low.arm.sha_armv4.sha1_compress_blocks
    (Absorbed sha1.compress sha1.H0) (P.length + message.length + 9 + 64) (2 ^ 32 - 1)
    (fun p s b hR hl _ hs => by
      apply WP.spec_mono (sha1_compresses hb s b hl (by omega))
      intro s' hh
      exact absorbed_append hR hl hh)
    P message bl re length state hR (by decide) (by scalar_tac) (by decide)
    ⟨hs1, hs2, hs3, hs4⟩ (by
      have h64 : (64#usize).val = 64 := by simp
      have h8 : (8#usize).val = 8 := by simp
      have := padZeros_lt (64#usize).val (8#usize).val message.length (by omega)
      omega)
    (by decide) (by omega)

end rind.armv7
