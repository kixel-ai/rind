module
public import Rind.HypothesisWitness
public import Rind.X86_64.HmacApi
public import Rind.X86_64.DigestApi
public import Rind.X86_64.Sha256Witnesses
public import Rind.X86_64.Md5
@[expose] public section

open Aeneas Aeneas.Std Result rind.spec
namespace rind.x86_64.witness

abbrev emptyBytes : Slice U8 := (Array.repeat 0#usize 0#u8).to_slice

private theorem blockBound : 128 ≤ maxInput := by unfold maxInput; scalar_tac

theorem digest (h : RunsSha512) : hypotheses_of% sha512_family_digest :=
  ⟨h, emptyBytes, /- bound -/ by decide, /- end -/ trivial⟩

theorem digestContext (h : RunsSha512) : hypotheses_of% sha512_family_context :=
  ⟨h, [], by decide, /- bound -/ by simp, /- end -/ trivial⟩

/-- HMAC-SHA-512's hypotheses. -/
theorem hmac512 (h : RunsHmac512) : RunsHmac .HMAC_SHA512 := ⟨h.sha512.1, h⟩

theorem newKey (h : RunsHmac512) : hypotheses_of% key_new_spec :=
  ⟨.HMAC_SHA512, hmac512 h, emptyBytes, by decide, trivial⟩

theorem key (h : RunsHmac512) : ∃ k, KeyOf .HMAC_SHA512 [] k := by
  obtain ⟨k, hk⟩ := WP.spec_exists (hmac_key_new_spec (sha512_hashSpec h.sha512) emptyBytes (by decide))
  exact ⟨.Sha512 k, rfl, hk⟩

theorem sign (h : RunsHmac512) : hypotheses_of% sign_spec := by
  obtain ⟨k, hk⟩ := key h
  exact ⟨.HMAC_SHA512, hmac512 h, [], k, hk, emptyBytes, blockBound, trivial⟩

theorem verify (h : RunsHmac512) : hypotheses_of% verify_spec := by
  obtain ⟨k, hk⟩ := key h
  exact ⟨.HMAC_SHA512, hmac512 h, [], k, hk, emptyBytes, emptyBytes, blockBound, trivial⟩

theorem withKey (h : RunsHmac512) : hypotheses_of% context_with_key_spec := by
  obtain ⟨k, hk⟩ := key h
  exact ⟨.HMAC_SHA512, hmac512 h, [], k, hk, trivial⟩

private theorem stream (h : RunsHmac512) : ∃ s, StreamOf .HMAC_SHA512 [] [] s := by
  obtain ⟨k, hk⟩ := key h
  exact WP.spec_exists (context_with_key_spec _ (hmac512 h) [] k hk)

theorem update (h : RunsHmac512) : hypotheses_of% context_update_spec' := by
  obtain ⟨s, hs⟩ := stream h
  exact ⟨.HMAC_SHA512, hmac512 h, [], [], s, hs, emptyBytes, blockBound, trivial⟩

theorem finish (h : RunsHmac512) : hypotheses_of% context_sign_spec := by
  obtain ⟨s, hs⟩ := stream h
  exact ⟨.HMAC_SHA512, hmac512 h, [], [], s, hs, blockBound, trivial⟩

theorem md5Digest (h : RunsMd5) : hypotheses_of% md5_digest_api_spec :=
  ⟨h, (Array.repeat 16#usize 0#u8).to_slice, trivial⟩

theorem md5Context (h : RunsMd5) : hypotheses_of% md5_context_spec :=
  ⟨h, [], trivial⟩

theorem sha1Hash (h : Sha1Checks) : hypotheses_of% sha1_hash :=
  ⟨sha1Blocks h, emptyBytes, by decide, trivial⟩

theorem sha1Digest (h : Sha1Checks) : hypotheses_of% sha1_digest_spec :=
  ⟨sha1Blocks h, emptyBytes, by decide, trivial⟩

theorem sha1Context (h : Sha1Checks) : hypotheses_of% sha1_context :=
  ⟨sha1Blocks h, [], by decide, trivial⟩

theorem sha1Sign (h : Sha1Checks) : hypotheses_of% hmac_sha1_sign :=
  ⟨sha1Blocks h, emptyBytes, emptyBytes, by decide, by unfold maxInput; scalar_tac, trivial⟩

theorem sha256Hash (h : Sha256Checks) : hypotheses_of% sha256_hash :=
  ⟨sha256Blocks h, emptyBytes, by decide, trivial⟩

theorem sha256Sign (h : Sha256Checks) : hypotheses_of% hmac_sha256_sign :=
  ⟨sha256Blocks h, emptyBytes, emptyBytes, by decide, by unfold maxInput; scalar_tac, trivial⟩

theorem hmacStart (h : Sha256Checks) : hypotheses_of% hmac_start_spec := by
  obtain ⟨k, hk⟩ := WP.spec_exists (hmac_key_new_spec (sha256_hashSpec (sha256Blocks h)) emptyBytes (by decide))
  exact ⟨_, _, _, _, _, _, _, _, _, _, sha256_hashSpec (sha256Blocks h), _, k, hk, trivial⟩

theorem hmacUpdate (h : Sha256Checks) : hypotheses_of% hmac_update_spec := by
  obtain ⟨k, hk⟩ := WP.spec_exists (hmac_key_new_spec (sha256_hashSpec (sha256Blocks h)) emptyBytes (by decide))
  obtain ⟨c, hc⟩ := WP.spec_exists (hmac_start_spec (sha256_hashSpec (sha256Blocks h)) _ k hk)
  exact ⟨_, _, _, _, _, _, _, _, _, _, sha256_hashSpec (sha256Blocks h), _, [], Slice U8,
    ⟨ok⟩, c, hc, emptyBytes, emptyBytes, rfl,
    by unfold maxInput; scalar_tac, trivial⟩

theorem hmacFinish (h : Sha256Checks) : hypotheses_of% hmac_finish_spec := by
  obtain ⟨k, hk⟩ := WP.spec_exists (hmac_key_new_spec (sha256_hashSpec (sha256Blocks h)) emptyBytes (by decide))
  obtain ⟨c, hc⟩ := WP.spec_exists (hmac_start_spec (sha256_hashSpec (sha256Blocks h)) _ k hk)
  exact ⟨_, _, _, _, _, _, _, _, _, _, sha256_hashSpec (sha256Blocks h), _, [], c, hc,
    by unfold maxInput; scalar_tac, trivial⟩

theorem digest256 (h : Sha256Checks) : hypotheses_of% digest_spec :=
  ⟨sha256Blocks h, emptyBytes, by decide, trivial⟩

theorem digestNew : hypotheses_of% digest_ctx_new_spec := trivial

theorem digestUpdate (h : Sha256Checks) : hypotheses_of% digest_ctx_update_spec := by
  obtain ⟨c, hc⟩ := WP.spec_exists digest_ctx_new_spec
  exact ⟨sha256Blocks h, [], c, hc, emptyBytes, by decide, trivial⟩

theorem digestFinish (h : Sha256Checks) : hypotheses_of% digest_ctx_finish_spec := by
  obtain ⟨c, hc⟩ := WP.spec_exists digest_ctx_new_spec
  exact ⟨sha256Blocks h, [], c, hc, by decide, trivial⟩

end rind.x86_64.witness
