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

private theorem kek (h : RunsAes) :
    ∃ k : mid.aes_kw.AesKek cipher.Aes128 mid.aes_kw.Kw (Std.Array U8 16#usize),
      KekIs .AES_128 kekBytes k := by
  obtain ⟨res, hr⟩ := WP.spec_exists (kek_new_spec h .AES_128 cipher.AES_128
    mid.aes_kw.Kw.Insts.RindMidAes_kwMode ⟨_, rfl, by decide⟩ kekKey
    ⟨bytes 16#usize, rfl, by decide⟩)
  obtain ⟨s, k, hs, -, hk⟩ := hr
  have hsval : s.val = kekKey.val := by
    have hs' := hs
    simp [cipher.AES_128, algorithm, kekKey,
      Array.Insts.CoreConvertAsRefSlice.as_ref] at hs'
    simpa [cipher.AES_128, algorithm, kekKey,
      Array.Insts.CoreConvertAsRefSlice.as_ref] using congrArg Slice.val hs'.symm
  rw [hsval] at hk
  exact ⟨k, by simpa [kekBytes] using hk⟩

private theorem kekp (h : RunsAes) :
    ∃ k : mid.aes_kw.AesKek cipher.Aes128 mid.aes_kw.Kwp (Std.Array U8 16#usize),
      KekIs .AES_128 kekBytes k := by
  obtain ⟨res, hr⟩ := WP.spec_exists (kek_new_spec h .AES_128 cipher.AES_128
    mid.aes_kw.Kwp.Insts.RindMidAes_kwMode ⟨_, rfl, by decide⟩ kekKey
    ⟨bytes 16#usize, rfl, by decide⟩)
  obtain ⟨s, k, hs, -, hk⟩ := hr
  have hsval : s.val = kekKey.val := by
    have hs' := hs
    simp [cipher.AES_128, algorithm, kekKey,
      Array.Insts.CoreConvertAsRefSlice.as_ref] at hs'
    simpa [cipher.AES_128, algorithm, kekKey,
      Array.Insts.CoreConvertAsRefSlice.as_ref] using congrArg Slice.val hs'.symm
  rw [hsval] at hk
  exact ⟨k, by simpa [kekBytes] using hk⟩

theorem kekNew (h : RunsAes) : hypotheses_of% kek_new_spec :=
  ⟨h, .AES_128, (cipher.Aes128 : Type 0), (mid.aes_kw.Kw : Type 0),
    (Std.Array U8 16#usize : Type 0), cipher.AES_128,
    mid.aes_kw.Kw.Insts.RindMidAes_kwMode,
    ⟨_, rfl, by decide⟩, kekKey, by
      exact ⟨⟨bytes 16#usize, rfl, by decide⟩, trivial⟩⟩

theorem kekWrap (h : RunsAes) : hypotheses_of% kek_wrap_spec := by
  obtain ⟨k, hk⟩ := kek h
  exact ⟨h, (cipher.Aes128 : Type 0), (mid.aes_kw.Kw : Type 0),
    (Std.Array U8 16#usize : Type 0), .AES_128, kekBytes, k, cipher.AES_128,
    mid.aes_kw.Kw.Insts.RindMidAes_kwMode, ⟨_, rfl, by decide⟩, hk,
    bytes 16#usize, bytes 24#usize, Nat.le_trans (by decide : 24 ≤ 32) maxBuffer, trivial⟩

theorem kekUnwrap (h : RunsAes) (held : low.entry.Entry.assert_held = ok ()) :
    hypotheses_of% kek_unwrap_spec := by
  obtain ⟨k, hk⟩ := kek h
  exact ⟨h, held, (cipher.Aes128 : Type 0), (mid.aes_kw.Kw : Type 0),
    (Std.Array U8 16#usize : Type 0), .AES_128, kekBytes, k, cipher.AES_128,
    mid.aes_kw.Kw.Insts.RindMidAes_kwMode, ⟨_, rfl, by decide⟩, hk,
    bytes 24#usize, bytes 16#usize, trivial⟩

theorem kekWrapPadded (h : RunsAes) : hypotheses_of% kek_wrap_padded_spec := by
  obtain ⟨k, hk⟩ := kek h
  exact ⟨h, (cipher.Aes128 : Type 0), (mid.aes_kw.Kw : Type 0),
    (Std.Array U8 16#usize : Type 0), .AES_128, kekBytes, k, cipher.AES_128,
    mid.aes_kw.Kw.Insts.RindMidAes_kwMode, ⟨_, rfl, by decide⟩, hk,
    bytes 8#usize, bytes 16#usize, Nat.le_trans (by decide : 23 ≤ 32) maxBuffer, trivial⟩

theorem kekUnwrapPadded (h : RunsAes) (held : low.entry.Entry.assert_held = ok ()) :
    hypotheses_of% kek_unwrap_padded_spec := by
  obtain ⟨k, hk⟩ := kek h
  exact ⟨h, held, (cipher.Aes128 : Type 0), (mid.aes_kw.Kw : Type 0),
    (Std.Array U8 16#usize : Type 0), .AES_128, kekBytes, k, cipher.AES_128,
    mid.aes_kw.Kw.Insts.RindMidAes_kwMode, ⟨_, rfl, by decide⟩, hk,
    bytes 16#usize, bytes 8#usize, trivial⟩

theorem kekWrapKey (h : RunsAes) : hypotheses_of% kek_wrap_key_spec := by
  obtain ⟨k, hk⟩ := kek h
  exact ⟨h, (cipher.Aes128 : Type 0), (Std.Array U8 16#usize : Type 0), .AES_128, kekBytes, k, cipher.AES_128,
    ⟨_, rfl, by decide⟩, hk, bytes 16#usize, bytes 24#usize,
    Nat.le_trans (by decide : 24 ≤ 32) maxBuffer, trivial⟩

theorem kekUnwrapKey (h : RunsAes) (held : low.entry.Entry.assert_held = ok ()) :
    hypotheses_of% kek_unwrap_key_spec := by
  obtain ⟨k, hk⟩ := kek h
  exact ⟨h, held, (cipher.Aes128 : Type 0), (Std.Array U8 16#usize : Type 0), .AES_128, kekBytes, k, cipher.AES_128,
    ⟨_, rfl, by decide⟩, hk, bytes 24#usize, bytes 16#usize, trivial⟩

theorem kekUnwrapPanicFree (h : RunsAes) (held : low.entry.Entry.assert_held = ok ()) :
    hypotheses_of% kek_unwrap_panic_free := by
  obtain ⟨k, hk⟩ := kek h
  obtain ⟨kp, hkp⟩ := kekp h
  exact ⟨h, held, (cipher.Aes128 : Type 0),
    (Std.Array U8 16#usize : Type 0), .AES_128, kekBytes, k, kp,
    cipher.AES_128, ⟨_, rfl, by decide⟩, hk, hkp,
    bytes 24#usize, bytes 16#usize, trivial⟩

theorem kekWrapPaddedKey (h : RunsAes) : hypotheses_of% kek_wrap_padded_key_spec := by
  obtain ⟨k, hk⟩ := kekp h
  exact ⟨h, (cipher.Aes128 : Type 0), (Std.Array U8 16#usize : Type 0), .AES_128, kekBytes, k,
    cipher.AES_128, ⟨_, rfl, by decide⟩, hk,
    bytes 8#usize, bytes 16#usize, Nat.le_trans (by decide : 23 ≤ 32) maxBuffer, trivial⟩

theorem kekUnwrapPaddedKey (h : RunsAes) (held : low.entry.Entry.assert_held = ok ()) :
    hypotheses_of% kek_unwrap_padded_key_spec := by
  obtain ⟨k, hk⟩ := kekp h
  exact ⟨h, held, (cipher.Aes128 : Type 0), (Std.Array U8 16#usize : Type 0), .AES_128, kekBytes, k,
    cipher.AES_128, ⟨_, rfl, by decide⟩, hk,
    bytes 16#usize, bytes 8#usize, trivial⟩

end rind.x86_64.witness
