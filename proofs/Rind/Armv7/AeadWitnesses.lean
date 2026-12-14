module
public import Rind.HypothesisWitness
public import Rind.Armv7.PanicFree
@[expose] public section

open Aeneas Aeneas.Std Result rind.vale
namespace rind.armv7.witness

private abbrev data := (Array.repeat 16#usize 0#u8).to_slice
private abbrev nonce : aead.Nonce := ⟨Array.repeat 12#usize 0#u8⟩
private abbrev tag : aead.Tag := ⟨Array.repeat 16#usize 0#u8⟩
private abbrev iv : aead.gcm.Iv := ⟨(Array.repeat 12#usize 0#u8).to_slice⟩
private abbrev key := bvs data.val
abbrev Held := low.entry.Entry.assert_held = ok ()

abbrev HwChecks := (∃ e, low.entry.Entry.new_secret = ok e) ∧
  ∃ t, low.arm.cpu.HaveCryptoExt.check = ok (some t)

-- One reachable hardware key suffices. Running the general constructor proof
-- would also assume the assembly contracts of the other dispatch paths.
private theorem keyReady (h : HwChecks) : ∃ k, KeyReady .AES_128 key k := by
  obtain ⟨t, -⟩ := h.2
  obtain ⟨a, ha⟩ := WP.spec_exists (hw_new_spec .AES_128 data (Or.inl ⟨rfl, rfl⟩) t)
  exact ⟨.AesGcm (.Hw a), rfl, .Hw a, rfl, hw_partsFor .AES_128 _ a ha⟩

theorem aesGcmOpen (h : HwChecks) (held : Held) : hypotheses_of% aes_gcm_open_panic_free := by
  obtain ⟨k, hk⟩ := keyReady h
  exact ⟨h.1, held, .AES_128, key, k, hk, nonce, data, data, trivial⟩

theorem aesGcmOpenTag (h : HwChecks) (held : Held) :
    hypotheses_of% aes_gcm_open_separate_tag_panic_free := by
  obtain ⟨k, hk⟩ := keyReady h
  exact ⟨h.1, held, .AES_128, key, k, hk, nonce, data, tag, data, trivial⟩

theorem gcmOpen (h : HwChecks) (held : Held) : hypotheses_of% gcm_key_open_panic_free := by
  obtain ⟨k, hk⟩ := keyReady h
  exact ⟨h.1, held, .AES_128, key, ⟨k, .Full⟩, hk, iv, by decide, data, data, trivial⟩

theorem gcmOpenTag (h : HwChecks) (held : Held) :
    hypotheses_of% gcm_key_open_separate_tag_panic_free := by
  obtain ⟨k, hk⟩ := keyReady h
  exact ⟨h.1, held, .AES_128, key, ⟨k, .Full⟩, hk, iv, by decide, data, data, data, trivial⟩

abbrev Checks := (∃ e, low.entry.Entry.new_secret = ok e) ∧ Held ∧
  ∃ o, low.arm.cpu.HaveNeon.check = ok o

private abbrev chachaKey : mid.chacha20poly1305.ChaCha20Poly1305 := ⟨Array.repeat 32#usize 0#u8⟩

private theorem live : chacha20poly1305.JointInputs data data := by
  refine ⟨0, 16, 32, ?_⟩
  unfold chacha20poly1305.disjoint
  decide

theorem chachaOpen (h : Checks) : hypotheses_of% chacha20_poly1305_open_panic_free := by
  obtain ⟨he, hh, o, ho⟩ := h
  exact ⟨he, hh, o, ho, bvs chachaKey.key.val, .ChaCha20Poly1305 chachaKey, ⟨chachaKey, rfl, rfl⟩,
    nonce, data, data, live, trivial⟩

theorem chachaOpenTag (h : Checks) : hypotheses_of% chacha20_poly1305_open_separate_tag_panic_free := by
  obtain ⟨he, hh, o, ho⟩ := h
  exact ⟨he, hh, o, ho, bvs chachaKey.key.val, .ChaCha20Poly1305 chachaKey, ⟨chachaKey, rfl, rfl⟩,
    nonce, data, tag, data, live, trivial⟩

theorem randomNonceOpen (h : Checks) : hypotheses_of% randomized_nonce_key_open_panic_free := by
  obtain ⟨he, hh, o, ho⟩ := h
  exact ⟨he, hh, o, ho, ⟨⟨chachaKey.key⟩⟩, ⟨Array.repeat 24#usize 0#u8⟩, data, data, live, trivial⟩

end rind.armv7.witness
