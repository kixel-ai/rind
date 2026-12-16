module
public import Rind.HypothesisWitness
public import Rind.X86_64.ChaCha20Poly1305
public import Rind.X86_64.ChaChaSealer
public import Rind.X86_64.ChaChaDispatchWitnesses
@[expose] public section

open Aeneas Aeneas.Std Result rind.spec
namespace rind.x86_64.witness
open rind.x86_64.chacha20 rind.x86_64.symmetric

-- BEGIN x86_64
abbrev SealIfma := ∃ t, low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_seal 0#usize = ok (some t)
abbrev OpenIfma := ∃ t, low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_open 0#usize = ok (some t)

abbrev SealFacts := Entry ∧ Sse41 ∧ SealIfma
abbrev OpenFacts := Entry ∧ Sse41 ∧ OpenIfma

-- The IFMA branch needs neither the other one-pass ABI nor its lane certificates.
theorem sealsZero (h : SealFacts) : Seals 0 := by
  obtain ⟨he, ⟨s, hs⟩, t, ht⟩ := h
  refine ⟨he, ?_⟩
  intro key nonce aad inout hl _
  have hlen : inout.len = 0#usize := UScalar.val_eq_imp _ _ hl
  simp only [low.x86_64.chacha20poly1305.seal, hlen, ht, hs, bind_ok]
  exact seal_ifma_spec t key nonce aad inout

theorem opensZero (h : OpenFacts) : Opens 0 := by
  obtain ⟨he, ⟨s, hs⟩, t, ht⟩ := h
  refine ⟨he, ?_⟩
  intro key nonce aad inout tag hl _
  have hlen : inout.len = 0#usize := UScalar.val_eq_imp _ _ hl
  simp only [low.x86_64.chacha20poly1305.open, hlen, ht, hs, bind_ok]
  exact open_ifma_dispatch_spec t key nonce aad inout tag
-- END x86_64

/- BEGIN aarch64
abbrev SealFacts := Entry ∧ SomeSve2
abbrev OpenFacts := SealFacts

theorem sealsZero (h : SealFacts) : Seals 0 := by
  obtain ⟨he, t, ht⟩ := h
  exact ⟨he, fun key nonce aad inout _ _ =>
    chacha20_poly1305_seal_sve2_spec t ht key nonce aad inout⟩

theorem opensZero (h : OpenFacts) : Opens 0 := by
  obtain ⟨he, t, ht⟩ := h
  exact ⟨he, fun key nonce aad inout tag _ _ =>
    WP.spec_mono (chacha20_poly1305_open_sve2_spec t ht key nonce aad inout tag)
      (opens_of_vg key nonce aad inout tag _ rfl)⟩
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
