import Rind.HypothesisWitness
import Rind.X86_64.ChaCha20Poly1305

open Aeneas Aeneas.Std Result rind.spec
namespace rind.x86_64.witness

private abbrev Entry := ∃ e, low.entry.Entry.new_secret = ok e
private abbrev Held := low.entry.Entry.assert_held = ok ()

-- BEGIN x86_64
private abbrev Sse41 := ∃ s, low.x86_64.cpu.HaveSse41.check = ok s
private abbrev SealIfma := ∃ t, low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_seal 0#usize = ok (some t)
private abbrev OpenIfma := ∃ t, low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_open 0#usize = ok (some t)

private abbrev SealFacts := Entry ∧ Held ∧ Sse41 ∧ SealIfma
private abbrev OpenFacts := Entry ∧ Held ∧ Sse41 ∧ OpenIfma

private theorem sealsZero (h : SealFacts) : Seals 0 := by
  obtain ⟨he, hh, hs, t, ht⟩ := h
  refine seals 0 ⟨he, hh, Or.inl ⟨⟨t, ?_⟩, hs⟩⟩
  intro l hl
  simpa [UScalar.val_eq_imp l 0#usize hl] using ht

private theorem opensZero (h : OpenFacts) : Opens 0 := by
  obtain ⟨he, hh, hs, t, ht⟩ := h
  refine opens 0 ⟨he, hh, Or.inl ⟨⟨t, ?_⟩, hs⟩⟩
  intro l hl
  simpa [UScalar.val_eq_imp l 0#usize hl] using ht
-- END x86_64

/- BEGIN aarch64
private abbrev SomeSve2 := ∃ t, low.x86_64.cpu.HaveSve2.check = ok (some t)

private abbrev SealFacts := Entry ∧ Held ∧ SomeSve2
private abbrev OpenFacts := SealFacts

private theorem sealsZero (h : SealFacts) : Seals 0 := by
  obtain ⟨he, hh, t, ht⟩ := h
  exact seals_sve2 (t := t) ⟨he, hh, ht⟩ 0

private theorem opensZero (h : OpenFacts) : Opens 0 := by
  obtain ⟨he, hh, t, ht⟩ := h
  exact opens_sve2 (t := t) ⟨he, hh, ht⟩ 0
END aarch64 -/

private abbrev bytes (n : Usize) := (Array.repeat n 0#u8).to_slice
private theorem bytesLength (n : Usize) : (bytes n).length = n.val := by
  simp [bytes, Slice.length, Array.val_to_slice]

private abbrev buffer : alloc.vec.Vec U8 := ⟨bytes 0#usize⟩
private abbrev key : mid.chacha20poly1305.ChaCha20Poly1305 := ⟨Array.repeat 32#usize 0#u8⟩
private abbrev nonce : aead.Nonce := ⟨Array.repeat 12#usize 0#u8⟩
private abbrev tag : aead.Tag := ⟨Array.repeat 16#usize 0#u8⟩
private theorem keyHolds : ChaChaKeyHolds (bvs key.key.val) (.ChaCha20Poly1305 key) :=
  ⟨key, rfl, rfl⟩

private theorem room : 16 ≤ Usize.max := by
  rcases Usize.bounds_eq with h | h <;> simp [h, U32.max_eq, U64.max_eq]

theorem chachaSeal (h : SealFacts) : hypotheses_of% chacha20_poly1305_seal :=
  ⟨_, _, keyHolds, nonce, bytes 0#usize, bytes 0#usize, (by simpa [bytesLength] using sealsZero h), trivial⟩

theorem chachaSealAppendTag (h : SealFacts) :
    hypotheses_of% chacha20_poly1305_seal_append_tag := by
  refine ⟨_, _, keyHolds, nonce, bytes 0#usize, alloc.vec.Vec U8, VecAsMut, VecExtend, buffer,
    bytes 0#usize, fun s => ⟨s⟩, vec_as_mut buffer, (by simpa [bytesLength] using sealsZero h), fun _ => True, fun _ => trivial, ?_, trivial⟩
  intro ct tag _ hlen _
  exact WP.spec_mono (vec_extend_tag ct tag 0 (by simpa [bytesLength] using hlen) room) (fun _ _ => trivial)

theorem chachaSealVec (h : SealFacts) :
    hypotheses_of% chacha20_poly1305_seal_append_tag_vec :=
  ⟨_, _, keyHolds, nonce, bytes 0#usize, buffer, sealsZero h, room, trivial⟩

theorem chachaOpenTag (h : OpenFacts) :
    hypotheses_of% chacha20_poly1305_open_separate_tag :=
  ⟨_, _, keyHolds, nonce, bytes 0#usize, tag, bytes 0#usize, (by simpa [bytesLength] using opensZero h), trivial⟩

theorem chachaOpen (h : OpenFacts) : hypotheses_of% chacha20_poly1305_open :=
  ⟨_, _, keyHolds, nonce, bytes 0#usize, bytes 16#usize, (by simpa [bytesLength] using opensZero h), trivial⟩

theorem randomNonceOpen (h : OpenFacts) : hypotheses_of% randomized_nonce_key_open :=
  ⟨⟨⟨key.key⟩⟩, ⟨Array.repeat 24#usize 0#u8⟩, bytes 0#usize, bytes 16#usize, (by simpa [bytesLength] using opensZero h), trivial⟩

end rind.x86_64.witness
