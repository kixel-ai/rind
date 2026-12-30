module
public import Rind.HypothesisWitness
public import Rind.Mcu.ChaChaApiWitnesses
public import Rind.Mcu.PanicFree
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

theorem dot : hypotheses_of% poly.dot_spec :=
  ⟨0#u32, 0#u32, 0#u32, 0#u32, 0#u32, 0#u32, 0#u32, 0#u32, 0#u32, 0#u32,
    by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, trivial⟩

theorem column : hypotheses_of% poly.column_val :=
  ⟨0#u64, 0#u32, 0, rfl, by decide, trivial⟩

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

private abbrev parts : Slice (Slice U8) := (Array.repeat 2#usize data).to_slice

theorem sealsAad (he : Entry) : hypotheses_of% seals_aad := ⟨he, parts, 16, trivial⟩

theorem opensAad (he : Entry) (hh : Held) : hypotheses_of% opens_aad := ⟨he, hh, parts, 16, trivial⟩

theorem chachaSeal (he : Entry) : hypotheses_of% chacha20_poly1305_seal :=
  chachaSealOfEmpty (seals he _ _)

theorem chachaAppend (he : Entry) : hypotheses_of% chacha20_poly1305_seal_append_tag :=
  chachaSealAppendTagOfEmpty (seals he _ _)

theorem chachaAppendVec (he : Entry) : hypotheses_of% chacha20_poly1305_seal_append_tag_vec :=
  chachaSealVecOfEmpty (seals he _ _)

theorem chachaOpenTag (he : Entry) (hh : Held) : hypotheses_of% chacha20_poly1305_open_separate_tag :=
  chachaOpenTagOfEmpty (opens he hh _ _)

theorem chachaOpen (he : Entry) (hh : Held) : hypotheses_of% chacha20_poly1305_open :=
  chachaOpenOfEmpty (opens he hh _ _)

theorem randomAppend (he : Entry) (hf : getrandom.Returns 24#usize) :
    hypotheses_of% randomized_nonce_key_seal_append_tag :=
  randomNonceAppendOfEmpty (seals he _ _) hf

theorem randomAppendVec (he : Entry) (hf : getrandom.Returns 24#usize) :
    hypotheses_of% randomized_nonce_key_seal_append_tag_vec :=
  randomNonceSealOfEmpty (seals he _ _) hf

theorem randomSealTag (he : Entry) (hf : getrandom.Returns 24#usize) :
    hypotheses_of% randomized_nonce_key_seal_separate_tag :=
  randomNonceSealTagOfEmpty (seals he _ _) hf

theorem randomOpen (he : Entry) (hh : Held) : hypotheses_of% randomized_nonce_key_open :=
  randomNonceOpenOfEmpty (opens he hh _ _)

private abbrev holds : ChaChaKeyHolds (rind.spec.bvs keyBytes.val) ⟨keyBytes⟩ := rfl
private abbrev oneData : ∀ p ∈ parts.val, p.length < 2 ^ 63 := by decide

theorem chachaOpenPanicFree (he : Entry) (hh : Held) : hypotheses_of% chacha20_poly1305_open_panic_free :=
  ⟨he, hh, _, ⟨keyBytes⟩, holds, nonce, parts, data, oneData, trivial⟩

theorem chachaOpenTagPanicFree (he : Entry) (hh : Held) :
    hypotheses_of% chacha20_poly1305_open_separate_tag_panic_free :=
  ⟨he, hh, _, ⟨keyBytes⟩, holds, nonce, parts, tag, data, oneData, trivial⟩

theorem randomOpenPanicFree (he : Entry) (hh : Held) : hypotheses_of% randomized_nonce_key_open_panic_free :=
  ⟨he, hh, (⟨keyBytes⟩ : mid.xchacha20poly1305.XChaCha20Poly1305), xnonce, parts, data, oneData, trivial⟩

end rind.mcu.witness
