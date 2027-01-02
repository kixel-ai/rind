module
public import Rind.HypothesisWitness
public import Rind.X86_64.AesKw
@[expose] public section

open Aeneas Aeneas.Std Result rind.vale
namespace rind.x86_64.witness
open rind.x86_64.aes

private abbrev bytes (n : Usize) := (Array.repeat n 0#u8).to_slice
private theorem maxBuffer : 32 ≤ Usize.max := by
  rcases Usize.bounds_eq with h | h <;> simp [h, U32.max_eq, U64.max_eq]

private abbrev kekBytes := bvs (bytes 16#usize).val
private abbrev kekKey := Array.repeat 16#usize 0#u8

private theorem kek {M : Type} (h : RunsAes) (mode : mid.aes_kw.Mode M) :
    ∃ k : mid.aes_kw.AesKek (CipherName .AES_128) M (Std.Array U8 (cipherKeyLen .AES_128)),
      KekIs .AES_128 kekBytes k := by
  obtain ⟨_, s, k, hs, _, hk⟩ := WP.spec_exists (kek_new_spec h .AES_128 mode kekKey)
  change Result.ok kekKey.to_slice = Result.ok s at hs
  cases Result.ok_injective hs
  exact ⟨k, hk⟩

theorem kekNew (h : RunsAes) : hypotheses_of% kek_new_spec :=
  ⟨h, .AES_128, (mid.aes_kw.Kw : Type 0),
    mid.aes_kw.Kw.Insts.RindMidAes_kwMode, kekKey, trivial⟩

theorem kekWrap (h : RunsAes) : hypotheses_of% kek_wrap_spec := by
  obtain ⟨k, hk⟩ := kek h mid.aes_kw.Kw.Insts.RindMidAes_kwMode
  exact ⟨h, (cipher.Aes128 : Type 0), (mid.aes_kw.Kw : Type 0),
    (Std.Array U8 16#usize : Type 0), .AES_128, kekBytes, k, cipherApi .AES_128,
    mid.aes_kw.Kw.Insts.RindMidAes_kwMode, ⟨_, cipher_api .AES_128⟩, hk,
    bytes 16#usize, bytes 24#usize, Nat.le_trans (by decide : 24 ≤ 32) maxBuffer, trivial⟩

theorem kekUnwrap (h : RunsAes) (held : low.entry.Entry.assert_held = ok ()) :
    hypotheses_of% kek_unwrap_spec := by
  obtain ⟨k, hk⟩ := kek h mid.aes_kw.Kw.Insts.RindMidAes_kwMode
  exact ⟨h, held, (cipher.Aes128 : Type 0), (mid.aes_kw.Kw : Type 0),
    (Std.Array U8 16#usize : Type 0), .AES_128, kekBytes, k, cipherApi .AES_128,
    mid.aes_kw.Kw.Insts.RindMidAes_kwMode, ⟨_, cipher_api .AES_128⟩, hk,
    bytes 24#usize, bytes 16#usize, trivial⟩

theorem kekWrapPadded (h : RunsAes) : hypotheses_of% kek_wrap_padded_spec := by
  obtain ⟨k, hk⟩ := kek h mid.aes_kw.Kwp.Insts.RindMidAes_kwMode
  exact ⟨h, (cipher.Aes128 : Type 0), (mid.aes_kw.Kwp : Type 0),
    (Std.Array U8 16#usize : Type 0), .AES_128, kekBytes, k, cipherApi .AES_128,
    mid.aes_kw.Kwp.Insts.RindMidAes_kwMode, ⟨_, cipher_api .AES_128⟩, hk,
    bytes 8#usize, bytes 16#usize, Nat.le_trans (by decide : 23 ≤ 32) maxBuffer, trivial⟩

theorem kekUnwrapPadded (h : RunsAes) (held : low.entry.Entry.assert_held = ok ()) :
    hypotheses_of% kek_unwrap_padded_spec := by
  obtain ⟨k, hk⟩ := kek h mid.aes_kw.Kwp.Insts.RindMidAes_kwMode
  exact ⟨h, held, (cipher.Aes128 : Type 0), (mid.aes_kw.Kwp : Type 0),
    (Std.Array U8 16#usize : Type 0), .AES_128, kekBytes, k, cipherApi .AES_128,
    mid.aes_kw.Kwp.Insts.RindMidAes_kwMode, ⟨_, cipher_api .AES_128⟩, hk,
    bytes 16#usize, bytes 8#usize, trivial⟩

theorem kekWrapKey (h : RunsAes) : hypotheses_of% kek_wrap_key_spec := by
  obtain ⟨k, hk⟩ := kek h mid.aes_kw.Kw.Insts.RindMidAes_kwMode
  exact ⟨h, .AES_128, kekBytes, k, hk, bytes 16#usize, bytes 24#usize,
    Nat.le_trans (by decide : 24 ≤ 32) maxBuffer, trivial⟩

theorem kekUnwrapKey (h : RunsAes) (held : low.entry.Entry.assert_held = ok ()) :
    hypotheses_of% kek_unwrap_key_spec := by
  obtain ⟨k, hk⟩ := kek h mid.aes_kw.Kw.Insts.RindMidAes_kwMode
  exact ⟨h, held, .AES_128, kekBytes, k, hk, bytes 24#usize, bytes 16#usize, trivial⟩

theorem kekUnwrapPanicFree (h : RunsAes) (held : low.entry.Entry.assert_held = ok ()) :
    hypotheses_of% kek_unwrap_panic_free := by
  obtain ⟨k, hk⟩ := kek h mid.aes_kw.Kw.Insts.RindMidAes_kwMode
  obtain ⟨kp, hkp⟩ := kek h mid.aes_kw.Kwp.Insts.RindMidAes_kwMode
  exact ⟨h, held, .AES_128, kekBytes, k, kp, hk, hkp,
    bytes 24#usize, bytes 16#usize, trivial⟩

theorem kekWrapPaddedKey (h : RunsAes) : hypotheses_of% kek_wrap_padded_key_spec := by
  obtain ⟨k, hk⟩ := kek h mid.aes_kw.Kwp.Insts.RindMidAes_kwMode
  exact ⟨h, .AES_128, kekBytes, k, hk,
    bytes 8#usize, bytes 16#usize, Nat.le_trans (by decide : 23 ≤ 32) maxBuffer, trivial⟩

theorem kekUnwrapPaddedKey (h : RunsAes) (held : low.entry.Entry.assert_held = ok ()) :
    hypotheses_of% kek_unwrap_padded_key_spec := by
  obtain ⟨k, hk⟩ := kek h mid.aes_kw.Kwp.Insts.RindMidAes_kwMode
  exact ⟨h, held, .AES_128, kekBytes, k, hk,
    bytes 16#usize, bytes 8#usize, trivial⟩

end rind.x86_64.witness
