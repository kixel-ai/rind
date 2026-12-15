module
public import Rind.HypothesisWitness
public import Rind.X86_64.HmacApi
public import Rind.X86_64.Md5
@[expose] public section

open Aeneas Aeneas.Std Result rind.spec
namespace rind.x86_64.witness

abbrev emptyBytes : Slice U8 := (Array.repeat 0#usize 0#u8).to_slice

private theorem blockBound : 128 ≤ maxInput := by unfold maxInput; scalar_tac

theorem digest (h : RunsSha512) : hypotheses_of% sha512_family_digest :=
  ⟨h, .SHA512, _, rfl, emptyBytes, trivial⟩

theorem digestContext (h : RunsSha512) : hypotheses_of% sha512_family_context :=
  ⟨h, .SHA512, _, rfl, [], by decide, trivial⟩

theorem newKey (h : RunsSha512) : hypotheses_of% key_new_spec :=
  ⟨.HMAC_SHA512, ⟨h.1, h⟩, emptyBytes, by decide, trivial⟩

theorem key (h : RunsSha512) : ∃ k, KeyOf .HMAC_SHA512 [] k := by
  obtain ⟨k, hk⟩ := WP.spec_exists (hmac_key_new_spec (sha512_hashSpec h) emptyBytes (by decide))
  exact ⟨.Sha512 k, rfl, hk⟩

theorem sign (h : RunsSha512) : hypotheses_of% sign_spec := by
  obtain ⟨k, hk⟩ := key h
  exact ⟨.HMAC_SHA512, ⟨h.1, h⟩, [], k, hk, emptyBytes, blockBound, trivial⟩

theorem verify (h : RunsSha512) : hypotheses_of% verify_spec := by
  obtain ⟨k, hk⟩ := key h
  exact ⟨.HMAC_SHA512, ⟨h.1, h⟩, [], k, hk, emptyBytes, emptyBytes, blockBound, trivial⟩

theorem withKey (h : RunsSha512) : hypotheses_of% context_with_key_spec := by
  obtain ⟨k, hk⟩ := key h
  exact ⟨.HMAC_SHA512, ⟨h.1, h⟩, [], k, hk, trivial⟩

private theorem stream (h : RunsSha512) : ∃ s, StreamOf .HMAC_SHA512 [] [] s := by
  obtain ⟨k, hk⟩ := key h
  exact WP.spec_exists (context_with_key_spec _ ⟨h.1, h⟩ [] k hk)

theorem update (h : RunsSha512) : hypotheses_of% context_update_spec' := by
  obtain ⟨s, hs⟩ := stream h
  exact ⟨.HMAC_SHA512, ⟨h.1, h⟩, [], [], s, hs, emptyBytes, blockBound, trivial⟩

theorem finish (h : RunsSha512) : hypotheses_of% context_sign_spec := by
  obtain ⟨s, hs⟩ := stream h
  exact ⟨.HMAC_SHA512, ⟨h.1, h⟩, [], [], s, hs, blockBound, trivial⟩

theorem md5Digest (h : RunsMd5) : hypotheses_of% md5_digest_api_spec :=
  ⟨h, (Array.repeat 16#usize 0#u8).to_slice, trivial⟩

theorem md5Context (h : RunsMd5) : hypotheses_of% md5_context_spec :=
  ⟨h, [], trivial⟩

end rind.x86_64.witness
