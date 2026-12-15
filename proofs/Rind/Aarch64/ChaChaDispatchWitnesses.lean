module
public import Rind.HypothesisWitness
public import Rind.Aarch64.ChaCha20Poly1305
public import Rind.Aarch64.ChaCha20Neon
@[expose] public section

open Aeneas Aeneas.Std Result
namespace rind.aarch64.witness
open rind.aarch64.symmetric

private abbrev key := Array.repeat 32#usize 0#u8
private abbrev nonce := Array.repeat 12#usize 0#u8
private abbrev tag := Array.repeat 16#usize 0#u8
private abbrev bytes (n : Usize) := (Array.repeat n 0#u8).to_slice
abbrev SomeSve2 := ∃ t, low.aarch64.cpu.HaveSve2.check = ok (some t)
abbrev NoSve2 := low.aarch64.cpu.HaveSve2.check = ok none
abbrev Entry := ∃ e, low.entry.Entry.new_secret = ok e
abbrev Held := low.entry.Entry.assert_held = ok ()

theorem sealSve2 (h : SomeSve2) : hypotheses_of% chacha20_poly1305_seal_sve2_spec := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t, ht, key, nonce, bytes 0#usize, bytes 0#usize, trivial⟩

theorem openSve2 (h : SomeSve2) : hypotheses_of% chacha20_poly1305_open_sve2_spec := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t, ht, key, nonce, bytes 0#usize, bytes 0#usize, tag, trivial⟩

-- This length selects NEON for both sealing and opening.
private theorem neonLength : (bytes 704#usize).length = 704 := by
  rw [Slice.length, Array.val_to_slice, Array.repeat_val, List.length_replicate]
  rfl

theorem sealNeon (h : NoSve2) : hypotheses_of% chacha20_poly1305_seal_neon_spec :=
  ⟨h, key, nonce, bytes 0#usize, bytes 704#usize, by rw [neonLength]; decide, trivial⟩

theorem openNeon (h : NoSve2) : hypotheses_of% chacha20_poly1305_open_neon_spec :=
  ⟨h, key, nonce, bytes 0#usize, bytes 704#usize, tag, by rw [neonLength]; decide, trivial⟩

theorem sealAwsLc (h : NoSve2) : hypotheses_of% chacha20_poly1305_seal_aws_lc_spec :=
  ⟨h, key, nonce, bytes 0#usize, bytes 0#usize, by decide, by decide, trivial⟩

theorem openAwsLc (hh : Held) (h : NoSve2) : hypotheses_of% chacha20_poly1305_open_aws_lc_spec :=
  ⟨hh, h, key, nonce, bytes 0#usize, bytes 0#usize, tag, by decide, by decide, trivial⟩

theorem sealsDispatch (he : Entry) (hh : Held) (hs : SomeSve2) : hypotheses_of% seals := by
  obtain ⟨t, ht⟩ := hs
  exact ⟨some t, ⟨he, hh, ht⟩, 0, trivial⟩

theorem opensDispatch (he : Entry) (hh : Held) (hs : SomeSve2) : hypotheses_of% opens := by
  obtain ⟨t, ht⟩ := hs
  exact ⟨some t, ⟨he, hh, ht⟩, 0, trivial⟩

theorem chachaCipher (h : RunsCipher) : hypotheses_of% chacha20_apply_keystream :=
  ⟨h, ⟨key⟩, nonce, 0#u32, bytes 0#usize, trivial⟩

end rind.aarch64.witness
