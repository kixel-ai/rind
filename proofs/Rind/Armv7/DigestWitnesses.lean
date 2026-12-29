module
public import Rind.HypothesisWitness
public import Rind.Armv7.DigestApi
public import Rind.Armv7.Sha256Entry
public import Rind.Armv7.Sha512
public import Rind.Armv7.Md5
public import Rind.Armv7.HmacApi
@[expose] public section

open Aeneas Aeneas.Std Result rind.spec
namespace rind.armv7.witness

/-- The returning entry guards and feature checks the SHA-256 routines take. -/
theorem sha256Blocks (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (held : low.entry.Entry.assert_held = ok ())
    (hc : ∃ t, low.arm.cpu.HaveCryptoExt.check = ok t)
    (hn : ∃ t, low.arm.cpu.HaveNeon.check = ok t) : Sha256Blocks :=
  ⟨he, held, hc, hn⟩

theorem sha256HashSpec (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (held : low.entry.Entry.assert_held = ok ())
    (hc : ∃ t, low.arm.cpu.HaveCryptoExt.check = ok t)
    (hn : ∃ t, low.arm.cpu.HaveNeon.check = ok t) : hypotheses_of% sha256_hashSpec :=
  ⟨sha256Blocks he held hc hn, trivial⟩

theorem sha256Context (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (held : low.entry.Entry.assert_held = ok ())
    (hc : ∃ t, low.arm.cpu.HaveCryptoExt.check = ok t)
    (hn : ∃ t, low.arm.cpu.HaveNeon.check = ok t) : hypotheses_of% sha256_context :=
  ⟨sha256Blocks he held hc hn, [(Array.repeat 64#usize 0#u8).to_slice],
    by simp [maxInput, U64.max_eq], by simp [Slice.length], trivial⟩

theorem sha256Compress (hc : ∃ o, low.arm.cpu.HaveCryptoExt.check = ok o)
    (hn : ∃ o, low.arm.cpu.HaveNeon.check = ok o) : hypotheses_of% sha256_compress_blocks_spec :=
  ⟨hc, hn, Array.repeat 8#usize 0#u32, (Array.repeat 64#usize 0#u8).to_slice, by decide, by decide, trivial⟩

theorem sha1Compress (hc : ∃ o, low.arm.cpu.HaveCryptoExt.check = ok o)
    (hn : ∃ o, low.arm.cpu.HaveNeon.check = ok o) : hypotheses_of% sha1_compress_blocks_spec :=
  ⟨hc, hn, Array.repeat 5#usize 0#u32, (Array.repeat 64#usize 0#u8).to_slice, by decide, by decide, trivial⟩

abbrev HashChecks :=
  (∃ e, low.entry.Entry.new_secret = ok e) ∧ low.entry.Entry.assert_held = ok () ∧
    (∃ t, low.arm.cpu.HaveCryptoExt.check = ok t) ∧ ∃ t, low.arm.cpu.HaveNeon.check = ok t

private theorem blocks (h : HashChecks) : Sha256Blocks := sha256Blocks h.1 h.2.1 h.2.2.1 h.2.2.2
private abbrev emptyBytes := (Array.repeat 0#usize 0#u8).to_slice
private theorem blockBound : 64 ≤ maxInput := by unfold maxInput; scalar_tac

theorem sha1Digest (h : HashChecks) : hypotheses_of% sha1_digest_spec :=
  ⟨blocks h, emptyBytes, by decide, by decide, trivial⟩

theorem sha1Context (h : HashChecks) : hypotheses_of% sha1_context :=
  ⟨blocks h, [], by decide, by simp, trivial⟩

theorem sha256Digest (h : HashChecks) : hypotheses_of% digest_spec :=
  ⟨blocks h, emptyBytes, by decide, by decide, trivial⟩

theorem sha256Update (h : HashChecks) : hypotheses_of% digest_ctx_update_spec := by
  obtain ⟨c, hc⟩ := WP.spec_exists digest_ctx_new_spec
  exact ⟨blocks h, [], c, hc, emptyBytes, by decide, by decide, trivial⟩

theorem sha256Finish (h : HashChecks) : hypotheses_of% digest_ctx_finish_spec := by
  obtain ⟨c, hc⟩ := WP.spec_exists digest_ctx_new_spec
  exact ⟨blocks h, [], c, hc, by decide, trivial⟩

theorem digest (h : RunsSha512) : hypotheses_of% sha512_family_digest :=
  ⟨h, emptyBytes, by decide, trivial⟩

theorem digestContext (h : RunsSha512) : hypotheses_of% sha512_family_context :=
  ⟨h, [], by decide, by simp, trivial⟩

theorem hmacHash (h : HashChecks) : hypotheses_of% hmac_sha256_sign :=
  ⟨blocks h, emptyBytes, emptyBytes, by decide, by decide, blockBound, by decide, trivial⟩

theorem hmac (h : HashChecks) : hypotheses_of% hmac_sign :=
  ⟨.HMAC_SHA256, ⟨h.1, blocks h⟩, emptyBytes, emptyBytes, by decide, by decide, blockBound, by decide, trivial⟩

theorem newKey (h : HashChecks) : hypotheses_of% key_new_spec :=
  ⟨.HMAC_SHA256, ⟨h.1, blocks h⟩, emptyBytes, by decide, by decide, trivial⟩

theorem key (h : HashChecks) : ∃ k, KeyOf .HMAC_SHA256 [] k := by
  obtain ⟨k, hk⟩ := WP.spec_exists (hmac_key_new_spec (sha256_hashSpec (blocks h)) emptyBytes (by decide) (by decide))
  exact ⟨.Sha256 k, rfl, hk⟩

theorem sign (h : HashChecks) : hypotheses_of% sign_spec := by
  obtain ⟨k, hk⟩ := key h
  exact ⟨.HMAC_SHA256, ⟨h.1, blocks h⟩, [], k, hk, emptyBytes, blockBound, by decide, trivial⟩

theorem verify (h : HashChecks) : hypotheses_of% verify_spec := by
  obtain ⟨k, hk⟩ := key h
  exact ⟨.HMAC_SHA256, ⟨h.1, blocks h⟩, [], k, hk, emptyBytes, emptyBytes, blockBound, by decide, trivial⟩

theorem withKey (h : HashChecks) : hypotheses_of% context_with_key_spec := by
  obtain ⟨k, hk⟩ := key h
  exact ⟨.HMAC_SHA256, ⟨h.1, blocks h⟩, [], k, hk, trivial⟩

private theorem stream (h : HashChecks) : ∃ s, StreamOf .HMAC_SHA256 [] [] s := by
  obtain ⟨k, hk⟩ := key h
  exact WP.spec_exists (context_with_key_spec _ ⟨h.1, blocks h⟩ [] k hk)

theorem update (h : HashChecks) : hypotheses_of% context_update_spec' := by
  obtain ⟨s, hs⟩ := stream h
  exact ⟨.HMAC_SHA256, ⟨h.1, blocks h⟩, [], [], s, hs, emptyBytes, blockBound, by decide, trivial⟩

theorem finish (h : HashChecks) : hypotheses_of% context_sign_spec := by
  obtain ⟨s, hs⟩ := stream h
  exact ⟨.HMAC_SHA256, ⟨h.1, blocks h⟩, [], [], s, hs, blockBound, trivial⟩

theorem clone (h : HashChecks) : hypotheses_of% stream_clone_spec := by
  obtain ⟨s, hs⟩ := stream h
  exact ⟨.HMAC_SHA256, ⟨h.1, blocks h⟩, [], [], s, hs, trivial⟩

theorem md5Digest (h : RunsMd5) : hypotheses_of% md5_digest_api_spec :=
  ⟨h, (Array.repeat 16#usize 0#u8).to_slice, trivial⟩

theorem md5Context (h : RunsMd5) : hypotheses_of% md5_context_spec :=
  ⟨h, [], trivial⟩

end rind.armv7.witness
