module
public import Rind.HypothesisWitness
public import Rind.X86_64.ChaCha20Poly1305
public import Rind.X86_64.ChaChaSealerApi
public import Rind.X86_64.ChaChaDispatchWitnesses
@[expose] public section

open Aeneas Aeneas.Std Result rind.spec
namespace rind.x86_64.witness
open rind.x86_64.chacha20 rind.x86_64.symmetric

/-- The API and HPKE witnesses need only the one-pass contract on empty inputs. -/
abbrev EmptySeal := Seals (Array.repeat 0#usize 0#u8).to_slice 0
abbrev EmptyOpen := Opens (Array.repeat 0#usize 0#u8).to_slice 0

private abbrev bytes (n : Usize) := (Array.repeat n 0#u8).to_slice
private theorem bytesLength (n : Usize) : (bytes n).length = n.val := by
  simp [bytes, Slice.length, Array.val_to_slice]

private abbrev buffer : alloc.vec.Vec U8 := ⟨bytes 0#usize⟩
private abbrev key : mid.chacha20poly1305.ChaCha20Poly1305 := ⟨Array.repeat 32#usize 0#u8⟩
private abbrev nonce : aead.Nonce := Array.repeat 12#usize 0#u8
private abbrev tag : aead.Tag := Array.repeat 16#usize 0#u8
private abbrev noAad : Slice (Slice U8) := (Array.make 1#usize [bytes 0#usize]).to_slice
private theorem short : ∀ p ∈ noAad.val, p.length < 2 ^ 63 := by
  simp [noAad, Std.Array.to_slice, Array.make, bytesLength]
/- armv7: private theorem fits : 0 < 2 ^ 32 ∧ (noAad.val.length ≤ 1 → (joined noAad).length + 0 + 200 ≤ 2 ^ 32) := by -/
/- armv7:   simp [noAad, joined, Std.Array.to_slice, Array.make] -/
private theorem sealsNone (h : EmptySeal) : SealsAad noAad 0 := seals_one h rfl
private theorem opensNone (h : EmptyOpen) : OpensAad noAad 0 := opens_one h rfl

private theorem room : 16 ≤ Usize.max := by
  rcases Usize.bounds_eq with h | h <;> simp [h, U32.max_eq, U64.max_eq]

/-- The empty `Vec` grows by the zeros of a tag. -/
private theorem grows (zeros : Slice U8) (hz : zeros.val = List.replicate 16 0#u8) :
    VecExtend.extend (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter U8) buffer zeros ⦃ g =>
      ∃ grown back, VecAsMut.as_mut g = ok (grown, back) ∧ True ⦄ :=
  WP.spec_mono (vec_grow buffer zeros (by
    rw [show zeros.length = 16 by simp [Slice.length, hz]]
    first | exact room | decide))
    fun _ ⟨g, b, h, _⟩ => ⟨g, b, h, trivial⟩

-- x86_64's runs VG's routines, so its audit states it.
/- COPY-BEGIN aarch64
theorem polyUnbounded : hypotheses_of% poly_simd.Unbounded.mac_spec :=
  ⟨key.key,[bytes 1#usize,bytes 1152#usize],trivial⟩
COPY-END aarch64 -/

theorem chachaSealOfEmpty (h : EmptySeal) : hypotheses_of% chacha20_poly1305_seal :=
  ⟨_, key, rfl, nonce, noAad, bytes 0#usize, by simpa [bytesLength] using sealsNone h, short, /- armv7: by simpa [bytesLength] using fits, -/ trivial⟩

theorem chachaSealAppendTagOfEmpty (h : EmptySeal) :
    hypotheses_of% chacha20_poly1305_seal_append_tag :=
  ⟨_, key, rfl, nonce, noAad, alloc.vec.Vec U8, VecAsMut, VecExtend, buffer,
    bytes 0#usize, fun s => ⟨s⟩, vec_as_mut buffer, by simpa [bytesLength] using sealsNone h, short, /- armv7: by simpa [bytesLength] using fits, -/
    fun _ _ => True, grows, trivial⟩

theorem chachaSealVecOfEmpty (h : EmptySeal) :
    hypotheses_of% chacha20_poly1305_seal_append_tag_vec :=
  ⟨_, key, rfl, nonce, noAad, buffer, sealsNone h, short, /- armv7: fits, -/ (by first | exact room | decide), trivial⟩

theorem chachaOpenTagOfEmpty (h : EmptyOpen) :
    hypotheses_of% chacha20_poly1305_open_separate_tag :=
  ⟨_, key, rfl, nonce, noAad, tag, bytes 0#usize, by simpa [bytesLength] using opensNone h, short, /- armv7: by simpa [bytesLength] using fits, -/ trivial⟩

theorem chachaOpenOfEmpty (h : EmptyOpen) : hypotheses_of% chacha20_poly1305_open :=
  ⟨_, key, rfl, nonce, noAad, bytes 16#usize, by simpa [bytesLength] using opensNone h, short, /- armv7: by simpa [bytesLength] using fits, -/ trivial⟩

private abbrev randomKey : aead.RandomizedNonceKey :=
  (⟨key.key⟩ : mid.xchacha20poly1305.XChaCha20Poly1305)

theorem randomNonceAppendOfEmpty (h : EmptySeal) (hf : getrandom.Returns 24#usize) :
    hypotheses_of% randomized_nonce_key_seal_append_tag := by
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  exact ⟨randomKey, noAad, alloc.vec.Vec U8, VecAsMut, VecExtend, buffer, bytes 0#usize, fun s => ⟨s⟩,
    vec_as_mut buffer, by simpa [bytesLength] using sealsNone h, short, /- armv7: by simpa [bytesLength] using fits, -/ r, out, hr, fun _ _ => True, grows, trivial⟩

theorem randomNonceSealOfEmpty (h : EmptySeal) (hf : getrandom.Returns 24#usize) :
    hypotheses_of% randomized_nonce_key_seal_append_tag_vec := by
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  exact ⟨randomKey, noAad, buffer, sealsNone h, short, /- armv7: fits, -/ by first | exact room | decide, r, out, hr, trivial⟩

theorem randomNonceSealTagOfEmpty (h : EmptySeal) (hf : getrandom.Returns 24#usize) :
    hypotheses_of% randomized_nonce_key_seal_separate_tag := by
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  exact ⟨randomKey, noAad, bytes 0#usize, by simpa [bytesLength] using sealsNone h, short,
    /- armv7: by simpa [bytesLength] using fits, -/ r, out, hr, trivial⟩

theorem randomNonceOpenOfEmpty (h : EmptyOpen) : hypotheses_of% randomized_nonce_key_open :=
  ⟨randomKey, Array.repeat 24#usize 0#u8, noAad, bytes 16#usize,
    by simpa [bytesLength] using opensNone h, short, /- armv7: by simpa [bytesLength] using fits, -/ trivial⟩

end rind.x86_64.witness
