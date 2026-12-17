module
public import Rind.HypothesisWitness
public import Rind.X86_64.ChaCha20Poly1305
public import Rind.X86_64.ChaChaSealer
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
private abbrev nonce : aead.Nonce := ⟨Array.repeat 12#usize 0#u8⟩
private abbrev tag : aead.Tag := ⟨Array.repeat 16#usize 0#u8⟩
private theorem keyHolds : ChaChaKeyHolds (bvs key.key.val) (.ChaCha20Poly1305 key) :=
  ⟨key, rfl, rfl⟩

private theorem room : 16 ≤ Usize.max := by
  rcases Usize.bounds_eq with h | h <;> simp [h, U32.max_eq, U64.max_eq]

-- BEGIN x86_64
theorem polyUnbounded (ha : ∃ t, low.x86_64.cpu.HaveAvx2.check = ok (some t)) :
    hypotheses_of% poly_simd.Unbounded.mac_spec := by
  obtain ⟨t,ht⟩ := ha
  exact ⟨⟨some .avx2, by simp [poly_simd.choose,ht]⟩,key.key,[bytes 1#usize,bytes 1152#usize],trivial⟩

theorem chachaSealer (he : Entry) (hu : ∃ s, low.x86_64.chacha20.VgState.uninit = ok s)
    (hv : ∃ a, low.x86_64.cpu.HaveAvx512Vl.check = ok a)
    (ha : ∃ b, low.x86_64.cpu.HaveAvx2.check = ok (some b))
    (hs : ∃ s, low.x86_64.cpu.HaveSsse3.check = ok s) :
    hypotheses_of% chacha20_poly1305_sealer := by
  obtain ⟨a,hv⟩ := hv
  obtain ⟨b,ha⟩ := ha
  obtain ⟨s,hs⟩ := hs
  have h : RunsCipher := ⟨he,hu,a,some b,s,hv,ha,hs,by simp⟩
  exact ⟨h,bytes 32#usize,nonce,bytes 13#usize,[bytes 1#usize,bytes 1152#usize],trivial⟩
-- END x86_64
/- BEGIN aarch64
theorem polyUnbounded : hypotheses_of% poly_simd.Unbounded.mac_spec :=
  ⟨⟨some .neon,rfl⟩,key.key,[bytes 1#usize,bytes 1152#usize],trivial⟩

theorem chachaSealer (h : RunsCipher) : hypotheses_of% chacha20_poly1305_sealer :=
  ⟨h,bytes 32#usize,nonce,bytes 13#usize,[bytes 1#usize,bytes 1152#usize],trivial⟩
END aarch64 -/

theorem chachaSealOfEmpty (h : EmptySeal) : hypotheses_of% chacha20_poly1305_seal :=
  ⟨_, _, keyHolds, nonce, bytes 0#usize, bytes 0#usize, (by simpa [bytesLength] using h), trivial⟩

theorem chachaSealAppendTagOfEmpty (h : EmptySeal) :
    hypotheses_of% chacha20_poly1305_seal_append_tag := by
  refine ⟨_, _, keyHolds, nonce, bytes 0#usize, alloc.vec.Vec U8, VecAsMut, VecExtend, buffer,
    bytes 0#usize, fun s => ⟨s⟩, vec_as_mut buffer, (by simpa [bytesLength] using h), fun _ => True, fun _ => trivial, ?_, trivial⟩
  intro ct tag _ hlen _
  exact WP.spec_mono (vec_extend_tag ct tag 0 (by simpa [bytesLength] using hlen) room) (fun _ _ => trivial)

theorem chachaSealVecOfEmpty (h : EmptySeal) :
    hypotheses_of% chacha20_poly1305_seal_append_tag_vec :=
  ⟨_, _, keyHolds, nonce, bytes 0#usize, buffer, h, room, trivial⟩

theorem chachaOpenTagOfEmpty (h : EmptyOpen) :
    hypotheses_of% chacha20_poly1305_open_separate_tag :=
  ⟨_, _, keyHolds, nonce, bytes 0#usize, tag, bytes 0#usize, (by simpa [bytesLength] using h), trivial⟩

theorem chachaOpenOfEmpty (h : EmptyOpen) : hypotheses_of% chacha20_poly1305_open :=
  ⟨_, _, keyHolds, nonce, bytes 0#usize, bytes 16#usize, (by simpa [bytesLength] using h), trivial⟩

theorem randomNonceOpenOfEmpty (h : EmptyOpen) : hypotheses_of% randomized_nonce_key_open :=
  ⟨⟨⟨key.key⟩⟩, ⟨Array.repeat 24#usize 0#u8⟩, bytes 0#usize, bytes 16#usize, (by simpa [bytesLength] using h), trivial⟩

end rind.x86_64.witness
