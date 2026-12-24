module
public import Rind.HypothesisWitness
public import Rind.Mcu.ChaCha20Poly1305Api
@[expose] public section

open Aeneas Aeneas.Std Result
namespace rind.mcu.witness

theorem hChaCha : hypotheses_of% chacha.hchacha20_spec :=
  ⟨Array.repeat 32#usize 0#u8, Array.repeat 16#usize 0#u8, trivial⟩

theorem cipher : hypotheses_of% chacha.cipher_spec :=
  ⟨⟨Array.repeat 8#usize 0#u32, Array.repeat 4#usize 0#u32⟩, (Array.repeat 0#usize 0#u8).to_slice, trivial⟩

private abbrev zero : rind.armv7.poly1305.Limbs := ⟨0, 0, 0, 0, 0⟩

theorem absorb : hypotheses_of% poly.absorb :=
  ⟨zero, ⟨256, 0, 0, 0, 0⟩, zero, 0, [0], by unfold poly.Acc; decide,
    by unfold poly.Tight; decide, by unfold poly.Tight; decide, Nat.ModEq.refl 0,
    rfl, by decide, by decide, trivial⟩

theorem split : hypotheses_of% poly.split_spec :=
  ⟨0#u32, 0#u32, 0#u32, 0#u32, 0#u32, 0#u32, 0#u32, 0#u32, 0#u32, 0#u32,
    by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, trivial⟩

theorem carry : hypotheses_of% poly.carry_spec :=
  ⟨0#u32, 0#u32, 0#u32, 0, by unfold poly.Split; decide, trivial⟩

theorem normalize : hypotheses_of% poly.normalize :=
  ⟨zero, by unfold poly.Acc; decide, trivial⟩

private abbrev keyBytes := Array.repeat 32#usize 0#u8
private abbrev nonce := Array.repeat 12#usize 0#u8
private abbrev xnonce := Array.repeat 24#usize 0#u8
private abbrev tag := Array.repeat 16#usize 0#u8
private abbrev data := tag.to_slice
private abbrev buffer : alloc.vec.Vec U8 := ⟨data⟩
abbrev Entry := ∃ e, low.entry.Entry.new_secret = ok e
abbrev Held := low.entry.Entry.assert_held = ok ()

-- One block each of AAD and ciphertext needs no padding and uses the same length word.
theorem mac : hypotheses_of% poly.mac_spec := by
  let empty := (Array.repeat 0#usize 0#u8).to_slice
  obtain ⟨len, hl⟩ := WP.spec_exists (chacha20poly1305.lenLeBytes_spec data.len)
  have h := chacha20poly1305.le_is_len data len hl
  exact ⟨keyBytes, data, empty, data, empty, len, len, rfl, rfl, h, h, trivial⟩

theorem sealSpec : hypotheses_of% chacha20poly1305.seal_spec :=
  ⟨keyBytes, nonce, data, data, trivial⟩

theorem openTag (hh : Held) : hypotheses_of% chacha20poly1305.open_spec :=
  ⟨hh, keyBytes, nonce, data, data, tag, trivial⟩

theorem encrypt (he : Entry) : hypotheses_of% chacha20poly1305.encrypt_spec :=
  ⟨he, ⟨keyBytes⟩, nonce, data, data, tag, by decide, trivial⟩

theorem decrypt (he : Entry) (hh : Held) : hypotheses_of% chacha20poly1305.decrypt_spec :=
  ⟨he, hh, ⟨keyBytes⟩, nonce, data, data, tag, by decide, trivial⟩

theorem xencrypt (he : Entry) : hypotheses_of% chacha20poly1305.xencrypt_spec :=
  ⟨he, ⟨keyBytes⟩, xnonce, data, data, tag, by decide, trivial⟩

theorem xdecrypt (he : Entry) (hh : Held) : hypotheses_of% chacha20poly1305.xdecrypt_spec :=
  ⟨he, hh, ⟨keyBytes⟩, xnonce, data, data, tag, by decide, trivial⟩

private theorem keyHolds :
    chacha20poly1305.ChaChaKeyHolds (rind.spec.bvs keyBytes.val) (.ChaCha20Poly1305 ⟨keyBytes⟩) :=
  ⟨⟨keyBytes⟩, rfl, rfl⟩

theorem chachaSeal (he : Entry) : hypotheses_of% chacha20poly1305.chacha20_poly1305_seal :=
  ⟨he, _, _, keyHolds, ⟨nonce⟩, data, data, by decide, trivial⟩

private theorem room : 32 ≤ Usize.max := by
  rcases Usize.bounds_eq with h | h <;> simp [h, U32.max_eq, U64.max_eq]

theorem chachaAppend (he : Entry) : hypotheses_of% chacha20poly1305.chacha20_poly1305_seal_append_tag := by
  refine ⟨he, _, _, keyHolds, ⟨nonce⟩, data, alloc.vec.Vec U8, VecAsMut, VecExtend, buffer,
    data, fun s => ⟨s⟩, vec_as_mut buffer, by decide, fun _ => True, ?_, trivial⟩
  intro ct t hlen _
  exact WP.spec_mono (chacha20poly1305.vec_extend_tag ct t 16 hlen room) fun _ _ => trivial

theorem chachaOpenTag (he : Entry) (hh : Held) :
    hypotheses_of% chacha20poly1305.chacha20_poly1305_open_separate_tag :=
  ⟨he, hh, _, _, keyHolds, ⟨nonce⟩, data, ⟨tag⟩, data, by decide, trivial⟩

theorem chachaOpen (he : Entry) (hh : Held) : hypotheses_of% chacha20poly1305.chacha20_poly1305_open :=
  ⟨he, hh, _, _, keyHolds, ⟨nonce⟩, data, data, by decide, trivial⟩

theorem randomAppend (he : Entry) (hf : getrandom.Returns 24#usize) :
    hypotheses_of% chacha20poly1305.randomized_nonce_key_seal_append_tag := by
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  refine ⟨he, ⟨⟨keyBytes⟩⟩, data, alloc.vec.Vec U8, VecAsMut, VecExtend, buffer, data, fun s => ⟨s⟩,
    vec_as_mut buffer, by decide, r, out, getrandom.fill_length hr, hr, fun _ => True, fun _ => trivial, ?_, trivial⟩
  intro _ ct t _ _ hlen _
  exact WP.spec_mono (chacha20poly1305.vec_extend_tag ct t 16 hlen room) fun _ _ => trivial

theorem randomAppendVec (he : Entry) (hf : getrandom.Returns 24#usize) :
    hypotheses_of% chacha20poly1305.randomized_nonce_key_seal_append_tag_vec := by
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  exact ⟨he, ⟨⟨keyBytes⟩⟩, data, buffer, by decide, r, out, getrandom.fill_length hr, hr, trivial⟩

theorem randomOpen (he : Entry) (hh : Held) : hypotheses_of% chacha20poly1305.randomized_nonce_key_open :=
  ⟨he, hh, ⟨⟨keyBytes⟩⟩, ⟨xnonce⟩, data, data, by decide, trivial⟩

end rind.mcu.witness
